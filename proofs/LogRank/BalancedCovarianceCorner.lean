import proofs.LogRank.BalancedBlockApprox
import proofs.LogRank.CleanBeforePatterns
import proofs.LogRank.CovarianceCorners

/-! A balanced Boolean column admits a one-block predictor with errors
linear in its bad-pair density. Removing errors before choosing a row
pattern yields a rank-one corner at an inverse-rank deficit threshold. -/

namespace LogRank.BalancedCovarianceCorner

open Finset Matrix IntegerVarianceFloor VarianceBlockApprox

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    {T : I→Type*} [∀ i,Fintype (T i)] [Nonempty I] [Nonempty X]

def errors (N B q : ℕ) := ((2*q+1)*B)/N

/-- A uniform bad-pair bound and two abundant output fibers per
column give a rectangle with identical row profiles. -/
theorem of_pairs (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (offset : Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (b t B q : ℕ) (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (balance : ∀ (y : Y) (varying : Bool),Fintype.card X≤q*(univ.filter (fun x ↦ M x y=if varying then 1 else 0)).card)
    (cap : ∀ y,badPairs (fun i x ↦ H i (pat i x) y)≤B)
    (budget : 2*(M.map (Int.castRingHom ℝ)).rank*errors (Fintype.card X) B q≤Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤b*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  choose anchor tag E small agrees using fun y ↦ BalancedBlockApprox.column (fun i x ↦ H i (pat i x) y)
    (fun x ↦ M x y) (offset y) q (fun x ↦ binary x y) (fun x ↦ decomp x y) (balance y)
  have bound (y : Y) : (E y).card≤errors (Fintype.card X) B q :=
    (small y).trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (cap y)))
  obtain ⟨L,Q,sizeL,sizeQ,agree⟩ := CleanBeforePatterns.half (M.map (Int.castRingHom ℝ))
    pat tag E _ b t blocks patterns bound (by
      intro y x hx z hz same
      have each (i : I) : H i (pat i x) y=H i (pat i z) y := by
        by_cases eqn : i=tag y
        · subst i; rw [same]
        · exact (agrees y x hx i eqn).trans (agrees y z hz i eqn).symm
      have eqn : M x y=M z y := by rw [decomp,decomp]; simp_rw [each]
      exact congrArg (Int.castRingHom ℝ) eqn) budget
  refine ⟨L,Q,sizeL,sizeQ,?_⟩
  intro y hy x hx z hz
  have same := agree y hy x hx z hz
  change (M x y:ℝ)=(M z y:ℝ) at same
  exact_mod_cast same

/-- The hypothesis may be stated as twice the variance deficit per
column. At fixed q the relative deficit budget scales as inverse rank. -/
theorem corner (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (offset : Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (b t B q : ℕ) (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (balance : ∀ (y : Y) (varying : Bool),Fintype.card X≤q*(univ.filter (fun x ↦ M x y=if varying then 1 else 0)).card)
    (deficit : ∀ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y))≤(B:ℤ))
    (budget : 2*(M.map (Int.castRingHom ℝ)).rank*errors (Fintype.card X) B q≤Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤b*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  apply of_pairs M pat H offset binary decomp b t B q blocks patterns balance _ budget
  intro y
  let h (i : I) (x : X) := H i (pat i x) y
  have total : IntegerCovarianceRigid.total h (offset y)=fun x ↦ M x y := funext (fun x ↦ (decomp x y).symm)
  have cap := IntegerCovarianceRigid.bad_le h (offset y) (by rw [total]; exact fun x ↦ binary x y)
  rw [total,←CovarianceCorners.pairs] at cap
  exact_mod_cast cap.trans (deficit y)

end LogRank.BalancedCovarianceCorner
