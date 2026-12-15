import proofs.MatrixMultiplicationRank.DirectSumSubstitution
import Mathlib.Data.Matrix.Rank

namespace AtomicGrid
open Matrix Module Submodule
variable {F : Type*} [Field F]

/-- The coefficient left by a dense atomic grid projects along x to ker ξ. -/
def project {X : Type*} [AddCommGroup X] [Module F X]
    (ξ : X →ₗ[F] F) (x w : X) : X := w - (ξ w / ξ x) • x

theorem project_in_kernel {X : Type*} [AddCommGroup X] [Module F X]
    (ξ : X →ₗ[F] F) (x w : X) (nonzero : ξ x ≠ 0) :
    ξ (project ξ x w) = 0 := by
  simp [project,div_mul_cancel₀ _ nonzero]

theorem project_fixed {X : Type*} [AddCommGroup X] [Module F X]
    (ξ : X →ₗ[F] F) (x w : X) (hw : ξ w = 0) : project ξ x w = w := by
  simp [project, hw]

theorem project_zero_iff {X : Type*} [AddCommGroup X] [Module F X]
    (ξ : X →ₗ[F] F) (x w : X) (nonzero : ξ x ≠ 0) :
    project ξ x w = 0 ↔ ∃ a : F, w = a • x := by
  constructor
  · exact fun h => ⟨_, sub_eq_zero.mp h⟩
  · rintro ⟨a,rfl⟩
    simp [project, mul_div_cancel_right₀ _ nonzero]

/-- Suppose independent outside output coordinates may be eliminated. On a
single surviving row, the leaf pairings flatten to an identity on I × E. -/
theorem row_cost {I E O T : Type*} [Fintype I] [Fintype E] [Fintype O] [Fintype T]
    [DecidableEq I] [DecidableEq E]
    (x : T → O → F) (y : T → E → F) (a : T → I → F) (b : T → I × E → F)
    (spanning : span F (Set.range x) = ⊤)
    (zero : ∀ i p, ∑ t, (a t i * b t p) • x t = 0)
    (value : ∀ i p, ∑ t, (a t i * b t p) • y t =
      fun e => (1 : Matrix (I × E) (I × E) F) (i,e) p) :
    Fintype.card I * Fintype.card E + Fintype.card O ≤ Fintype.card T := by
  classical
  obtain ⟨s,v,count,vals⟩ :=
    DirectSumSubstitution.remove_spanning_axis x y (fun t i p => a t i * b t p)
      (fun i p e => (1 : Matrix (I × E) (I × E) F) (i,e) p) spanning zero value
  let L : Matrix (I × E) s F := fun ie t => a t.val ie.1 * v t.val ie.2
  let R : Matrix s (I × E) F := fun t p => b t.val p
  have h : L * R = 1 := by
    ext ⟨i,e⟩ p
    have z := congrFun (vals i p) e
    rw [Matrix.mul_apply,Finset.sum_coe_sort s (fun t => a t i * v t e * b t p)]
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using z
  have r := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  rw [h] at r
  simp only [Matrix.rank_one,Fintype.card_prod,Fintype.card_coe] at r
  simp only [Module.finrank_pi] at count
  omega

#print axioms project_in_kernel
#print axioms project_fixed
#print axioms project_zero_iff
#print axioms row_cost
end AtomicGrid
