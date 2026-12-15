import proofs.LogRank.ZeroBorderRank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Normalize a sign matrix at one row and one column. The Boolean matrix
recording the remaining negative signs has a zero border and rank exactly
one less than the original sign matrix. -/

namespace LogRank.AnchoredSignTable

open Matrix

noncomputable section

variable {X Y K : Type*}

def scale [Mul K] (A : Matrix X Y K) (row : X → K) (col : Y → K) : Matrix X Y K :=
  fun x y ↦ row x * A x y * col y

/-- Independent nonzero scalings of the rows and columns preserve rank. -/
theorem scale_rank [Field K] [Fintype X] [Fintype Y] (A : Matrix X Y K) (row : X → K) (col : Y → K)
    (rn : ∀ x,row x≠0) (cn : ∀ y,col y≠0) : (scale A row col).rank = A.rank := by
  classical
  have repr : scale A row col = (Matrix.diagonal row * A) * Matrix.diagonal col := by
    ext x y
    simp [scale,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have left : IsUnit (Matrix.diagonal row).det := by
    rw [Matrix.det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun x _ ↦ rn x)
  have right : IsUnit (Matrix.diagonal col).det := by
    rw [Matrix.det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun y _ ↦ cn y)
  rw [repr,Matrix.rank_mul_eq_left_of_isUnit_det _ _ right,Matrix.rank_mul_eq_right_of_isUnit_det _ _ left]

def dephase (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) : Matrix X Y ℝ :=
  fun x y ↦ S x y * S x₀ y * S x y₀ * S x₀ y₀

def boolean (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) : Matrix X Y ℝ :=
  fun x y ↦ (1 - dephase S x₀ y₀ x y) / 2

theorem square (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (x : X) (y : Y) :
    (dephase S x₀ y₀ x y)^2=1 := by simp [dephase,mul_pow,signs]

theorem row_one (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (y : Y) :
    dephase S x₀ y₀ x₀ y=1 := by
  calc _ = (S x₀ y)^2*(S x₀ y₀)^2 := by unfold dephase; ring
       _ = _ := by simp [signs]

theorem col_one (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (x : X) :
    dephase S x₀ y₀ x y₀=1 := by
  calc _ = (S x y₀)^2*(S x₀ y₀)^2 := by unfold dephase; ring
       _ = _ := by simp [signs]

theorem zero_row (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (y : Y) :
    boolean S x₀ y₀ x₀ y=0 := by simp [boolean,row_one S x₀ y₀ signs y]

theorem zero_col (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (x : X) :
    boolean S x₀ y₀ x y₀=0 := by simp [boolean,col_one S x₀ y₀ signs x]

theorem binary (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (x : X) (y : Y) :
    boolean S x₀ y₀ x y=0 ∨ boolean S x₀ y₀ x y=1 := by
  have sq := square S x₀ y₀ signs x y
  let v := dephase S x₀ y₀ x y
  have fact : (v-1)*(v+1)=0 := by change v^2=1 at sq; nlinarith
  change (1-v)/2=0 ∨ (1-v)/2=1
  rcases mul_eq_zero.mp fact with one|neg
  · left; linarith
  · right; linarith

variable [Fintype X] [Fintype Y]

theorem dephase_rank (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) :
    (dephase S x₀ y₀).rank=S.rank := by
  have nonzero (x : X) (y : Y) : S x y≠0 := fun z ↦ by simpa [z] using signs x y
  have form : dephase S x₀ y₀ = scale S (fun x ↦ S x y₀*S x₀ y₀) (fun y ↦ S x₀ y) := by
    ext x y
    unfold dephase scale
    ring
  rw [form]
  exact scale_rank S _ _ (fun x ↦ mul_ne_zero (nonzero x y₀) (nonzero x₀ y₀)) (nonzero x₀)

/-- The anchor row and column split off one full dimension. -/
theorem rank_split (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) :
    S.rank = (boolean S x₀ y₀).rank+1 := by
  let B := boolean S x₀ y₀
  let D := scale B (fun _ ↦ 2) (fun _ ↦ 1)
  have rankD : D.rank=B.rank := scale_rank B _ _ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have zerosR (y) : D x₀ y=0 := by simp [D,scale,B,zero_row S x₀ y₀ signs]
  have zerosC (x) : D x y₀=0 := by simp [D,scale,B,zero_col S x₀ y₀ signs]
  have complement : ZeroBorderRank.complement D = dephase S x₀ y₀ := by
    ext x y
    change 1 - 2*((1-dephase S x₀ y₀ x y)/2)*1 = dephase S x₀ y₀ x y
    ring
  have split := ZeroBorderRank.complement_rank D x₀ y₀ zerosR zerosC
  rw [complement,dephase_rank S x₀ y₀ signs,rankD] at split
  exact split

end
end LogRank.AnchoredSignTable
