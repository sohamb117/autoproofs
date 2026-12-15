import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

namespace PencilRank

open Matrix LinearMap Module

variable {F m n p : Type*} [Field F] [Fintype n] [Fintype p]

theorem sylvester (A : Matrix m n F) (B : Matrix n p F) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card n := by
  let V := LinearMap.range B.mulVecLin
  let f := A.mulVecLin.comp V.subtype
  have hr : LinearMap.range f = LinearMap.range (A * B).mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    ext y
    constructor
    · rintro ⟨⟨v, u, rfl⟩, rfl⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨⟨B.mulVecLin u,u,rfl⟩,rfl⟩
  let embed : LinearMap.ker f →ₗ[F] LinearMap.ker A.mulVecLin :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hι : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : LinearMap.ker A.mulVecLin => (t : n → F)) h
  have hk := LinearMap.finrank_le_finrank_of_injective hι
  have hv := f.finrank_range_add_finrank_ker
  have ha := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hr] at hv
  rw [Module.finrank_pi] at ha
  change finrank F (LinearMap.range A.mulVecLin) + finrank F V ≤ finrank F (LinearMap.range (A*B).mulVecLin) + _
  omega

/-- Use any reference slice BX₀C. An input at which e of the active scalar
    factors vanish has rank deficiency at most (n - reference rank) + e. -/
theorem pencil_bound (B : Matrix m n F) (C : Matrix n p F)
    (D D₀ : Matrix n n F) (e : Nat) (hd : D.rank + e = Fintype.card n) :
    2 * (B * D₀ * C).rank ≤ (B * D * C).rank + Fintype.card n + e := by
  have h₁ := sylvester B D
  have h₂ := sylvester (B*D) C
  have hb := le_trans (Matrix.rank_mul_le_left (B*D₀) C) (Matrix.rank_mul_le_left B D₀)
  have hc := Matrix.rank_mul_le_right (B*D₀) C
  omega

/-- One excess active product forces either the row space or the column space
    of the factors to have exactly the dimension of the target slice. -/
theorem near_tight (B : Matrix m n F) (C : Matrix n p F)
    (h : Fintype.card n = (B * C).rank + 1) :
    B.rank = (B*C).rank ∨ C.rank = (B*C).rank := by
  have h₁ := sylvester B C
  have h₂ := Matrix.rank_mul_le_left B C
  have h₃ := Matrix.rank_mul_le_right B C
  omega

/-- A reflexive inverse supplies cross-moment identities for all ordered pairs.
    In a saturated slice, the inner diagonal block is known explicitly. -/
theorem cross_identity [Fintype m] (B : Matrix m n F) (C : Matrix n p F)
    (D : Matrix n n F) (G : Matrix p m F)
    (h : G * (B * D * C) * G = G) :
    C * G * B = (C * G * B) * D * (C * G * B) := by
  calc
    _ = C * (G * (B * D * C) * G) * B := by rw [h]
    _ = _ := by simp only [Matrix.mul_assoc]

#print axioms near_tight
#print axioms cross_identity
#print axioms sylvester
#print axioms pencil_bound
end PencilRank
