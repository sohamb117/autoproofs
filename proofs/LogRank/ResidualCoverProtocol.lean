import proofs.LogRank.SignedCoverOutput
import proofs.LogRank.ResidualUnambiguous
import proofs.LogRank.CovarianceAverage
import proofs.LogRank.DensePrimeTerminal
import proofs.LogRank.CovarianceDescent

/-! Comparing each input to a column-dependent anchor produces a
positive rectangle count. After cleaning a sparse residual, the cover
is disjoint on a dense Cartesian product. -/

namespace LogRank.ResidualCoverProtocol

open Finset Matrix UniversalCompletion RankCutProtocol IntegerVarianceFloor SignedCoverOutput

variable {X Y J : Type*}

def coverBits (h : ℕ) := h*(2*h+1)+1

theorem from_reference [Fintype J] (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (ref : Y→ℤ) (bit : ∀ y,ref y=0 ∨ ref y=1) (A : J→X→Bool) (D : J→Y→Bool)
    (cover : ∀ x y,((SignedPivot.hits A D x y).card:ℤ)=if M x y=ref y then 0 else 1)
    (h : ℕ) (labels : Fintype.card J+1≤2^h) :
    ∃ p : Protocol X Y,p.cost≤coverBits h ∧ ∀ x y,p.eval x y=M x y := by
  classical
  have single (x y) : (SignedPivot.hits A D x y).card≤1 := by
    have eqn := cover x y
    split at eqn <;> omega
  obtain ⟨p,cost,ev⟩ := SignedCoverOutput.protocol A D single h labels
  refine ⟨.bob (fun y ↦ decide (ref y=1)) (recolor (1-·) p) p,?_,?_⟩
  · simpa only [Protocol.cost,recolor_cost,max_self,coverBits] using Nat.succ_le_succ cost
  · intro x y
    rcases bit y with b|b <;> rcases binary x y with a|a <;>
      simp only [Protocol.eval,recolor_eval,ev,cover,a,b] <;> norm_num

variable {I : Type*} [Fintype I] [Fintype X] [Fintype Y] {T : I→Type*} [∀ i,Fintype (T i)]

omit [∀ i,Fintype (T i)] in
/-- Small average covariance yields many columns with few exceptional
ordered row pairs. -/
theorem good_columns (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y) (B : ℕ)
    (average : 2*(∑ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤(B:ℤ)*Fintype.card Y) :
    ∃ G : Finset Y,Fintype.card Y≤2*G.card ∧ ∀ y : G,
      VarianceBlockApprox.badPairs (fun i x ↦ H i (pat i x) y.val)≤B := by
  classical
  let f (y : Y) (i : I) (x : X) := H i (pat i x) y
  let deficit (y : Y) := 2*((∑ i,gap (f y i))-gap (fun x ↦ M x y))
  have nonneg (y : Y) : 0≤deficit y := by
    have total : IntegerCovarianceRigid.total (f y) (offset y)=fun x ↦ M x y := funext (fun x ↦ (decomp x y).symm)
    have bound := IntegerCovarianceRigid.variance_le (f y) (offset y) (by rw [total]; exact fun x ↦ binary x y)
    rw [total] at bound
    exact mul_nonneg (by decide) (sub_nonneg.mpr bound)
  let G := univ.filter (fun y ↦ deficit y≤(B:ℤ))
  have columns : Fintype.card Y≤2*G.card := CovarianceAverage.half_good deficit B nonneg average
  have pairBound (y : G) : VarianceBlockApprox.badPairs (f y.val)≤B := by
    have total : IntegerCovarianceRigid.total (f y.val) (offset y.val)=fun x ↦ M x y.val :=
      funext (fun x ↦ (decomp x y.val).symm)
    have cap := IntegerCovarianceRigid.bad_le (f y.val) (offset y.val) (by rw [total]; exact fun x ↦ binary x y.val)
    rw [total,←CovarianceCorners.pairs] at cap
    exact_mod_cast cap.trans ((mem_filter.mp y.property).2)
  exact ⟨G,columns,pairBound⟩

/-- A sparse residual yields a public protocol on a rectangle that
retains at least half of each input side. Averages use all columns;
no balance promise on either output color is required. -/
theorem dense [Nonempty X] (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (B h : ℕ) (labels : Fintype.card (Σ i,T i)+1≤2^h)
    (average : 2*(∑ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤(B:ℤ)*Fintype.card Y)
    (budget : 2*Fintype.card (Σ i,T i)*(B/Fintype.card X)≤Fintype.card X) :
    ∃ L : Finset X,∃ G : Finset Y,Fintype.card X≤2*L.card ∧ Fintype.card Y≤2*G.card ∧
      Works M L G (coverBits h) := by
  classical
  obtain ⟨G,columns,pairBound⟩ := good_columns M pat H offset binary decomp B average
  obtain ⟨a,A,D,L,rows,exactCover⟩ := ResidualUnambiguous.clean
    (M.submatrix id (Subtype.val : G→Y)) pat (fun i t y ↦ H i t y.val) (fun y ↦ offset y.val)
    (fun x y ↦ binary x y.val) (fun x y ↦ decomp x y.val) B pairBound
  have half : Fintype.card X≤2*L.card := by rw [Nat.mul_assoc] at budget; omega
  refine ⟨L,G,half,columns,?_⟩
  apply from_reference (sectionMatrix M L G) (fun x y ↦ binary x.val y.val)
    (fun y ↦ M (a y) y.val) (fun y ↦ binary (a y) y.val) (fun j x ↦ A j x.val) D _ h labels
  exact fun x y ↦ exactCover x.val x.property y

/-- The monochromatic-corner density exponent is two selection bits
plus the disjoint-cover protocol cost. -/
theorem monochrome [Nonempty X] (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (B h : ℕ) (labels : Fintype.card (Σ i,T i)+1≤2^h)
    (average : 2*(∑ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤(B:ℤ)*Fintype.card Y)
    (budget : 2*Fintype.card (Σ i,T i)*(B/Fintype.card X)≤Fintype.card X) :
    ∃ U : Finset X,∃ V : Finset Y,∃ v : ℤ,(∀ x∈U,∀ y∈V,M x y=v) ∧
      Fintype.card X*Fintype.card Y≤2^(coverBits h+2)*(U.card*V.card) := by
  obtain ⟨L,G,left,right,works⟩ := dense M pat H offset binary decomp B h labels average budget
  obtain ⟨U,_,V,_,v,mono,large⟩ := DensePrimeTerminal.monochrome_of_works M L G _ works
  refine ⟨U,V,v,mono,(Nat.mul_le_mul left right).trans ?_⟩
  calc
    _ = 4*(L.card*G.card) := by ring
    _ ≤ 4*(2^(coverBits h)*(U.card*V.card)) := Nat.mul_le_mul_left _ large
    _ = _ := by rw [pow_add]; ring

end LogRank.ResidualCoverProtocol
