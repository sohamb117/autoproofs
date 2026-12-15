import proofs.MatrixMultiplicationRank.StructuralDefect

namespace TensorDefect
open Matrix LinearMap Module
variable {F I S T J : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- Taking arbitrary rows and columns bounds the rank of every minor. -/
theorem minor_rank_le {U V : Type*} [Fintype U] [Fintype V]
    (N : Matrix U U F) (rows cols : V → U) : (N.submatrix rows cols).rank ≤ N.rank := by
  classical
  let L : Matrix V U F := fun x y => if rows x=y then 1 else 0
  let R : Matrix U V F := fun x y => if x=cols y then 1 else 0
  have hv : L*N*R=N.submatrix rows cols := by
    ext i j
    simp [Matrix.mul_apply,L,R,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq']
  rw [← hv]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The defect for any selected part of a formula is a principal submatrix of the complete one. -/
theorem partial_defect_bound (A B C : T → M I F) (h : Formula A B C) (e : S ↪ T) :
    (defect (A ∘ e) (B ∘ e) (C ∘ e)).rank + (Fintype.card I)^3 ≤ ∑ t, (A t).rank := by
  let f : I×S → I×T := fun k => (k.1,e k.2)
  have sub : (defect A B C).submatrix f f = defect (A ∘ e) (B ∘ e) (C ∘ e) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    change defect A B C (x,e i) (y,e j) = _
    simp [defect_apply,Function.comp_apply]
  have bound := minor_rank_le (defect A B C) f f
  rw [sub] at bound
  have eq := defect_rank A B C h
  omega

#print axioms partial_defect_bound
end TensorDefect
