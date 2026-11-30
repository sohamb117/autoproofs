import proofs.LogRank.IntegerCovarianceRigid
import proofs.LogRank.VarianceBlockApprox
import proofs.LogRank.ApproximateBlockCorners

/-! Small negative total covariance yields an exact corner. A column
is approximated by one block. A rank-sized collection of columns then
suffices to repair all errors on a single large rectangle. -/

namespace LogRank.CovarianceCorners

open Finset Matrix IntegerVarianceFloor

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

omit [Fintype I] in
/-- Both definitions count the same ordered pairs. -/
theorem pairs (H : I→X→ℤ) :
    VarianceBlockApprox.badPairs H=IntegerCovarianceRigid.badCount H := by
  classical
  unfold VarianceBlockApprox.badPairs VarianceBlockApprox.neighbors IntegerCovarianceRigid.badCount
  have eqn : (∑ p : X×X,if IntegerCovarianceRigid.Bad H p.1 p.2 then (1:ℕ) else 0)=
      (univ.filter (fun p : X×X ↦ IntegerCovarianceRigid.Bad H p.1 p.2)).card := by simp
  rw [←eqn,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  exact (sum_boole (α:=ℕ) (fun y ↦ IntegerCovarianceRigid.Bad H y x) univ).symm

variable {T : I→Type*} [∀ i,Fintype (T i)]

/-- A nonnegative cap on twice the variance deficit gives this
pointwise bound on the number of erroneous rows per column. -/
def rowErrors (N B : ℕ) := B/N+Nat.sqrt B

/-- An explicit inverse-square sufficient threshold for the rank-cleaning
budget. The floor handles small and empty rectangles. -/
theorem budget_of_square (N B r t : ℕ) (bound : B≤(N/(4*t*r))^2) :
    2*t*r*rowErrors N B≤N := by
  by_cases empty : N=0
  · subst N; simp at bound; simp [bound,rowErrors]
  have pos : 0<N := Nat.pos_of_ne_zero empty
  let c := N/(4*t*r)
  have small : c≤N := Nat.div_le_self _ _
  have sq : Nat.sqrt B≤c := (Nat.sqrt_le_sqrt bound).trans_eq (by simpa only [pow_two] using Nat.sqrt_eq c)
  have div : B/N≤c := by
    apply Nat.le_of_mul_le_mul_right (c:=N) _ pos
    calc
      (B/N)*N ≤ B := Nat.div_mul_le_self _ _
      _ ≤ c*c := by simpa [c,pow_two] using bound
      _ ≤ c*N := Nat.mul_le_mul_left _ small
  calc
    _ ≤ 2*t*r*(c+c) := Nat.mul_le_mul_left _ (Nat.add_le_add div sq)
    _ = c*(4*t*r) := by ring
    _ ≤ N := Nat.div_mul_le_self _ _

/-- In a signed block representation the only smallness assumptions
are the block count, alphabet sizes and a second-moment deficit. The
resulting rectangle is exact, with identical row profiles. -/
theorem corner [Nonempty I] [Nonempty X] (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (b t B : ℕ) (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (variance : ∀ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y))≤(B:ℤ))
    (budget : 2*t*(M.map (Int.castRingHom ℝ)).rank*rowErrors (Fintype.card X) B≤Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤b*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  let h (y : Y) (i : I) (x : X) := H i (pat i x) y
  have totals (y : Y) : IntegerCovarianceRigid.total (h y) (offset y)=fun x ↦ M x y :=
    funext (fun x ↦ (decomp x y).symm)
  have bad (y : Y) : VarianceBlockApprox.badPairs (h y)≤B := by
    have cap := IntegerCovarianceRigid.bad_le (h y) (offset y) (by rw [totals]; exact fun x ↦ binary x y)
    rw [totals,←pairs] at cap
    exact_mod_cast cap.trans (variance y)
  choose a tag E card close using fun y ↦ VarianceBlockApprox.approximate (h y)
  have errors (y) : (E y).card≤rowErrors (Fintype.card X) B :=
    (card y).trans (Nat.add_le_add (Nat.div_le_div_right (bad y)) (Nat.sqrt_le_sqrt (bad y)))
  obtain ⟨L,Q,denseL,denseQ,same⟩ := ApproximateBlockCorners.corner (M.map (Int.castRingHom ℝ))
    pat tag E _ b t blocks patterns errors (by
      intro y x hx z hz matchPat
      have each (i : I) : H i (pat i x) y=H i (pat i z) y := by
        by_cases eq : i=tag y
        · subst i; rw [matchPat]
        · exact (close y x hx i eq).trans (close y z hz i eq).symm
      have eqn : M x y=M z y := by rw [decomp,decomp]; simp_rw [each]
      simpa only [Matrix.map_apply] using congrArg (Int.castRingHom ℝ) eqn) budget
  refine ⟨L,Q,denseL,denseQ,?_⟩
  intro y hy x hx z hz
  have eqn := same y hy x hx z hz
  change (M x y:ℝ)=(M z y:ℝ) at eqn
  exact_mod_cast eqn

end LogRank.CovarianceCorners
