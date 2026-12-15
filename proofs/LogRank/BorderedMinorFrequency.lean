import proofs.LogRank.SparsePivotExponent
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! An intrinsic low-rank approximation from the frequency of nonzero
bordered minors. All pivot lists are ordered, and repetitions are allowed. -/

namespace LogRank.BorderedMinorFrequency

open Matrix Finset

variable {X Y I K : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
  [Field K] [DecidableEq K]

abbrev Anchor (I X Y : Type*) := (I → X) × (I → Y)

def good (M : Matrix X Y K) : Finset (Anchor I X Y) :=
  univ.filter (fun a ↦ (M.submatrix a.1 a.2).det≠0)

def bordered (M : Matrix X Y K) (a : Anchor I X Y) (x : X) (y : Y) :
    Matrix (I ⊕ Unit) (I ⊕ Unit) K :=
  M.submatrix (Sum.elim a.1 (fun _ ↦ x)) (Sum.elim a.2 (fun _ ↦ y))

def extensions (M : Matrix X Y K) (a : Anchor I X Y) : ℕ :=
  ∑ x : X,(univ.filter (fun y ↦ (bordered M a x y).det≠0)).card

/-- The determinant frequency restricted to invertible anchors has an
anchor with at most this many nonzero extensions per cell. -/
theorem select (M : Matrix X Y K) (A : Finset (Anchor I X Y)) (available : A.Nonempty)
    (a d : ℕ) (mass : d*(∑ v∈A,extensions M v) ≤ a*(Fintype.card X*Fintype.card Y)*A.card) :
    ∃ v∈A,d*extensions M v ≤ a*(Fintype.card X*Fintype.card Y) := by
  obtain ⟨v,hv,small⟩ := A.exists_min_image (extensions M) available
  refine ⟨v,hv,Nat.le_of_mul_le_mul_right (c:=A.card) ?_ (card_pos.mpr available)⟩
  calc
    _ = d*∑ _w∈A,extensions M v := by simp; ring
    _ ≤ d*∑ w∈A,extensions M w := Nat.mul_le_mul_left _ (sum_le_sum small)
    _ ≤ _ := mass

/-- The unrestricted numerator also suffices. With independent, uniform,
ordered pivot coordinates this is the ratio of nonsingularity
probabilities for the larger and smaller minors. -/
theorem select_all (M : Matrix X Y K) (available : (good (I:=I) M).Nonempty)
    (a d : ℕ) (mass : d*(∑ v : Anchor I X Y,extensions M v) ≤
      a*(Fintype.card X*Fintype.card Y)*(good (I:=I) M).card) :
    ∃ v∈good (I:=I) M,d*extensions M v ≤ a*(Fintype.card X*Fintype.card Y) := by
  apply select M _ available a d
  exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ ↦ Nat.zero_le _))).trans mass

omit [Fintype X] [Fintype Y] [DecidableEq K] in
/-- Each residual entry is a bordered determinant divided by the pivot
determinant. Therefore its support requires only minors of the input. -/
theorem border_det (M : Matrix X Y K) (v : Anchor I X Y)
    (pivot : (M.submatrix v.1 v.2).det≠0) (x : X) (y : Y) :
    (bordered M v x y).det=(M.submatrix v.1 v.2).det*
      (M-M.submatrix id v.2*(M.submatrix v.1 v.2)⁻¹*M.submatrix v.1 id) x y := by
  let P := M.submatrix v.1 v.2
  let B : Matrix I Unit K := fun i _ ↦ M (v.1 i) y
  let C : Matrix Unit I K := fun _ j ↦ M x (v.2 j)
  let D : Matrix Unit Unit K := fun _ _ ↦ M x y
  letI := P.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr pivot)
  have form : bordered M v x y = fromBlocks P B C D := by
    ext (i|i) (j|j) <;> rfl
  rw [form,det_fromBlocks₁₁,invOf_eq_nonsing_inv,det_unique (D-C*P⁻¹*B)]
  simp only [P,B,C,D,Matrix.sub_apply,Matrix.mul_apply,Matrix.submatrix_apply,id_eq]

theorem support (M : Matrix X Y K) (v : Anchor I X Y)
    (pivot : (M.submatrix v.1 v.2).det≠0) :
    (∑ x,SparsePivotDescent.degree
      (M-M.submatrix id v.2*(M.submatrix v.1 v.2)⁻¹*M.submatrix v.1 id) x)=extensions M v := by
  apply sum_congr rfl
  intro x _
  apply congrArg Finset.card
  apply filter_congr
  intro y _
  rw [border_det M v pivot,mul_ne_zero_iff]
  simp [pivot]

end LogRank.BorderedMinorFrequency
