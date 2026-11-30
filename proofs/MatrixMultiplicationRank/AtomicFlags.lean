import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace AtomicFlags
open Matrix
variable {F : Type*} [CommRing F]
abbrev M (F : Type*) := Matrix (Fin 3) (Fin 3) F

def transition (x : F) : M F := !![1,0,0; 1,1,0; x,1,1]

/-- Columns extending the prescribed vectors and dual rows at the j-th atom. -/
def vectors (x f : F) : Fin 3 → M F :=
  ![1, !![1,0,0; -1,1,0; f,0,1], !![1,0,0; -1,1,0; 1-x,-1,1]]

def forms (x f : F) : Fin 3 → M F :=
  ![1, !![1,0,0; 1,1,0; -f,0,1], transition x]

theorem dual (x f : F) (j : Fin 3) : vectors x f j * forms x f j = 1 := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b
  all_goals simp [vectors,forms,transition,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  all_goals ring

theorem fixed_column (x f : F) (j k i : Fin 3) (h : j≤k) :
    vectors x f j i k = (1 : M F) i k := by
  fin_cases j <;> fin_cases k <;> fin_cases i <;> simp_all [vectors,Matrix.one_apply]

theorem fixed_row (x f : F) (j k i : Fin 3) (h : k≤j) :
    forms x f j k i = transition x k i := by
  fin_cases j <;> fin_cases k <;> fin_cases i <;> simp_all [forms,transition,Matrix.one_apply]

/-- The three retained projector summands recover each full physical slice. -/
theorem slice (x f : F) (j row col : Fin 3) :
    ∑ k, vectors x f j row k * forms x f j k col = (1 : M F) row col :=
  congrFun (congrFun (dual x f j) row) col

/-- Integer certificate rule for a leaf in the binary first-factor count proof.
Signed rows permit either side of a previous integer branch. -/
theorem weighted_cover {J A : Type*} [Fintype J] [Fintype A]
    (n : A → ℤ) (w b : J → ℤ) (row : J → A → ℤ) (scale : ℤ)
    (counts : ∀ a, 0 ≤ n a) (weights : ∀ j, 0 ≤ w j)
    (constraints : ∀ j, ∑ a, row j a * n a ≤ b j)
    (cover : ∀ a, scale ≤ ∑ j, w j * row j a) (ten : ∑ a, n a = 10)
    (strict : ∑ j, w j * b j < 10 * scale) : False := by
  have bound : scale * 10 ≤ ∑ j, w j * b j := calc
    scale * 10 = ∑ a, scale * n a := by rw [← ten, Finset.mul_sum]
    _ ≤ ∑ a, (∑ j, w j * row j a) * n a := by
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (cover a) (counts a)
    _ = ∑ j, w j * (∑ a, row j a * n a) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, w j * b j := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (constraints j) (weights j)
  omega

/-- Over any ring of characteristic two the binary hollow transition matrix
kills the all-ones column, whereas this column is nonzero over a field. -/
theorem hollow_kills_ones (two : (1:F)+1=0) :
    (!![0,1,1; 1,0,1; 1,1,0] : M F).mulVec (fun _ => 1) = 0 := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,two]

/-- Three lines and their annihilating covectors in the binary plane,
represented by entries zero or one for the finite parity replay. -/
def hollowVector : Fin 3 → Fin 2 → Nat := ![![1,0], ![0,1], ![1,1]]
def hollowRow : Fin 3 → Fin 2 → Nat := ![![0,1], ![1,0], ![1,1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem hollow_residual : ∀ a b d e h s : Fin 2,
    ((if b=d ∧ e=h ∧ s=a then 1 else 0) +
      ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        if j≠k ∧ k≠l ∧ j≠l then hollowVector j a * hollowRow l b *
          hollowVector k d * hollowRow j e * hollowVector l h * hollowRow k s else 0) % 2 =
      (if a=b ∧ d=e ∧ h=s then 1 else 0) := by decide

#print axioms hollow_residual
#print axioms hollow_kills_ones
#print axioms weighted_cover
#print axioms dual
#print axioms fixed_column
#print axioms fixed_row
#print axioms slice
end AtomicFlags
