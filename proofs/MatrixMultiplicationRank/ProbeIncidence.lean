import proofs.MatrixMultiplicationRank.StructuralDefect
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace ProbeIncidence
open Matrix
variable {F T N B : Type*} [Field F] [Fintype T] [Fintype N] [Fintype B]

/-- Quotient a three-vector by the line (1,x,y), with the alternating pairing
on its two coordinates absorbed into the left matrix. -/
def leftAt (x y : F) : Matrix (Fin 3) (Fin 2) F :=
  ![![y,-x], ![0,1], ![-1,0]]

def rightAt (x y : F) : Matrix (Fin 2) (Fin 3) F :=
  ![![-x,1,0], ![-y,0,1]]

def left (w x y : T → F) (c : T → N → F) : Matrix (Fin 3 × N) (T × Fin 2) F :=
  fun p t => w t.1 * c t.1 p.2 * leftAt (x t.1) (y t.1) p.1 t.2

def right (x y : T → F) (b : T → B → F) : Matrix (T × Fin 2) (Fin 3 × B) F :=
  fun t q => b t.1 q.2 * rightAt (x t.1) (y t.1) t.2 q.1

omit [Fintype N] [Fintype B] in
/-- The three coefficient equations of the zero tensor make the two incidence
matrices orthogonal. No injectivity or generic position is assumed. -/
theorem product_zero (w x y : T → F) (c : T → N → F) (b : T → B → F)
    (zero : ∀ (d : Fin 3) k l, ∑ t, (w t * c t k * b t l) * (![1,x t,y t] d) = 0) :
    left w x y c * right x y b = 0 := by
  classical
  ext ⟨p,k⟩ ⟨q,l⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  calc
    _ = ∑ t, (w t * c t k * b t l) *
        ((leftAt (x t) (y t) * rightAt (x t) (y t)) p q) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [left,right,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    _ = _ := by
      have z0 := zero 0 k l
      have zx := zero 1 k l
      have zy := zero 2 k l
      fin_cases p <;> fin_cases q <;>
        simp_all [leftAt,rightAt,Matrix.mul_apply,Fin.sum_univ_two,Finset.sum_neg_distrib, mul_comm (y _) (x _)]

theorem rank_sum (w x y : T → F) (c : T → N → F) (b : T → B → F)
    (zero : ∀ (d : Fin 3) k l, ∑ t, (w t * c t k * b t l) * (![1,x t,y t] d) = 0) :
    (left w x y c).rank + (right x y b).rank ≤ 2 * Fintype.card T := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero (product_zero w x y c b zero)
  simpa [mul_comm] using h

variable {I : Type*} [Fintype I] [DecidableEq I]

def probe (A : T → TensorDefect.M I F) (η : I → F) (t : T) (p : I) : F :=
  ∑ j, A t p j * η j

theorem contracted (A B C : T → TensorDefect.M I F) (exactness : TensorDefect.Formula A B C)
    (η : I → F) (p y z k l : I) :
    ∑ t, probe A η t p * B t y z * C t k l = if z=k ∧ l=p then η y else 0 := by
  classical
  calc
    _ = ∑ j, η j * ∑ t, A t p j * B t y z * C t k l := by
      unfold probe
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      unfold TensorDefect.Formula at exactness
      simp_rw [exactness]
      by_cases hz : z=k <;> by_cases hl : l=p <;>
        simp [hz,hl,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']

/-- Every linear map interpolating the C factors at a nonzero probe has
three symmetric coefficient matrices. This reduces 27 unknowns to 18. -/
theorem symmetric_interpolation (A B C : T → TensorDefect.M I F)
    (exactness : TensorDefect.Formula A B C) (η : I → F) (hy : ∃ y, η y ≠ 0)
    (L : I → I → I → F) (d : T → F)
    (hits : ∀ t p, (∑ k, ∑ l, L p k l * C t k l) = d t * probe A η t p) :
    ∀ p z q, L p z q = L q z p := by
  classical
  obtain ⟨y,hn⟩ := hy
  have fold (p q z : I) :
      (∑ t, probe A η t q * B t y z * (∑ k, ∑ l, L p k l * C t k l)) = L p z q * η y := by
    calc
      _ = ∑ k, ∑ l, L p k l * ∑ t, probe A η t q * B t y z * C t k l := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        simp_rw [contracted A B C exactness]
        simp [ite_and,mul_ite,Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq']
  intro p z q
  apply mul_right_cancel₀ hn
  rw [← fold p q z, ← fold q p z]
  simp_rw [hits]
  apply Finset.sum_congr rfl
  intro t _
  ring

#print axioms contracted
#print axioms symmetric_interpolation
#print axioms product_zero
#print axioms rank_sum
end ProbeIncidence
