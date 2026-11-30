import proofs.MatrixMultiplicationRank.StructuralDefect

set_option maxHeartbeats 1200000

namespace TensorDefect
open Matrix LinearMap Module

variable {F : Type*} [Field F]

/-- The fixed vectors of `g ∘ p` and `p ∘ g` correspond via `p` and `g`. -/
private theorem residual_nullity {X Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] (g : X →ₗ[F] Y) (p : Y →ₗ[F] X) :
    finrank F (LinearMap.ker (LinearMap.id - g.comp p)) =
      finrank F (LinearMap.ker (LinearMap.id - p.comp g)) := by
  let e : LinearMap.ker (LinearMap.id - g.comp p) ≃ₗ[F]
      LinearMap.ker (LinearMap.id - p.comp g) :=
    { toFun := fun x => ⟨p x, by
        have hx : (x : Y) - g (p x) = 0 := x.2
        change p x - p (g (p x)) = 0
        rw [← sub_eq_zero.mp hx, sub_self]⟩
      invFun := fun y => ⟨g y, by
        have hy : (y : X) - p (g y) = 0 := y.2
        change g y - g (p (g y)) = 0
        rw [← sub_eq_zero.mp hy, sub_self]⟩
      left_inv := fun x => Subtype.ext (sub_eq_zero.mp (show (x:Y) - g (p x) = 0 from x.2)).symm
      right_inv := fun y => Subtype.ext (sub_eq_zero.mp (show (y:X) - p (g y) = 0 from y.2)).symm
      map_add' := by intro x y; apply Subtype.ext; exact p.map_add _ _
      map_smul' := by intro c x; apply Subtype.ext; exact p.map_smul _ _ }
  exact e.finrank_eq

/-- Two complementary rank defects agree after accounting for the ambient dimensions. -/
theorem rank_residual_transfer {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Z : Matrix m m F) (L : Matrix m n F) (R : Matrix n m F) :
    (Z-Z*(L*R)*Z).rank + Fintype.card n = Z.rank + (1-R*(Z*L)).rank := by
  classical
  let d := Z.mulVecLin
  let g := d.rangeRestrict.comp L.mulVecLin
  let p := R.mulVecLin.comp (LinearMap.range d).subtype
  let a := LinearMap.id - g.comp p
  let b := LinearMap.id - p.comp g
  have ka : (Z-Z*(L*R)*Z).mulVecLin =
      ((LinearMap.range d).subtype.comp a).comp d.rangeRestrict := by
    apply LinearMap.ext
    intro x
    change (Z-Z*(L*R)*Z).mulVecLin x = d x - d (L.mulVecLin (R.mulVecLin (d x)))
    simp [d, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have kb : (1-R*(Z*L)).mulVecLin = b := by
    apply LinearMap.ext
    intro x
    change (1-R*(Z*L)).mulVecLin x = x - R.mulVecLin (d (L.mulVecLin x))
    simp [d, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  have ra : (Z-Z*(L*R)*Z).rank = finrank F (LinearMap.range a) := by
    change finrank F (LinearMap.range (Z-Z*(L*R)*Z).mulVecLin) = _
    rw [ka, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_rangeRestrict _),
      LinearMap.range_comp]
    exact Submodule.finrank_map_subtype_eq _ _
  have rb : (1-R*(Z*L)).rank = finrank F (LinearMap.range b) := by
    change finrank F (LinearMap.range (1-R*(Z*L)).mulVecLin) = _
    rw [kb]
  have da := a.finrank_range_add_finrank_ker
  have db := b.finrank_range_add_finrank_ker
  have dims := residual_nullity g p
  change finrank F (LinearMap.ker a) = finrank F (LinearMap.ker b) at dims
  change _ = Z.rank at da
  simp only [Module.finrank_fintype_fun_eq_card] at db
  omega

variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- All coefficient errors, arranged as one square matrix. -/
def residual (A B C : T → M I F) : Matrix (Cube I) (Cube I) F := 1 - V B * (D A * U C)

theorem defect_residual_rank (A B C : T → M I F) :
    (defect A B C).rank + (Fintype.card I)^3 =
      (∑ t, (A t).rank) + (residual A B C).rank := by
  have z := rank_residual_transfer (D A) (U C) (V B)
  rw [rank_block] at z
  simpa [defect, residual, Cube, pow_succ, Nat.mul_assoc] using z

theorem formula_of_split (A B C : T → M I F) (hp : V B * (D A * U C) = 1) : Formula A B C := by
  classical
  intro x y p q r s
  have h := congrArg (fun Z : Matrix (Cube I) (Cube I) F => Z (p,x,q) (y,s,r)) hp
  change (V B * (D A * U C)) (p,x,q) (y,s,r) = _ at h
  rw [Matrix.mul_apply] at h
  simp only [Fintype.sum_prod_type, V, DU_apply, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  calc
    _ = ∑ t, B t p q * (A t x y * C t r s) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := h.trans (by
      by_cases hy : y=p <;> by_cases hr : q=r <;> by_cases hs : s=x <;>
        simp_all [Matrix.one_apply,Prod.mk.injEq,eq_comm])

/-- A certificate by rank, valid for every possible rank sum and field. -/
theorem formula_iff_defect_rank (A B C : T → M I F) :
    Formula A B C ↔ (defect A B C).rank + (Fintype.card I)^3 = ∑ t, (A t).rank := by
  refine ⟨defect_rank A B C,fun h => ?_⟩
  have eq := defect_residual_rank A B C
  have hz := matrix_zero_of_rank_zero (residual A B C) (by omega)
  exact formula_of_split A B C (sub_eq_zero.mp hz).symm

/-- Pairwise mixed products and a rank budget are a complete construction criterion. -/
theorem saturated_packing_iff (A B C : T → M I F)
    (tight : (∑ t, (A t).rank) = (Fintype.card I)^3) :
    Formula A B C ↔ ∀ i j, A i * (B j * C i) * A j = if i=j then A i else 0 := by
  refine ⟨fun h => saturated_products A B C h tight,fun h => ?_⟩
  have hz : defect A B C = 0 := by
    ext ⟨x,i⟩ ⟨y,j⟩
    rw [defect_apply,h]
    by_cases eq : i=j <;> simp [eq]
  apply (formula_iff_defect_rank A B C).mpr
  simp [hz,tight]

#print axioms rank_residual_transfer
#print axioms defect_residual_rank
#print axioms formula_iff_defect_rank
#print axioms saturated_packing_iff
end TensorDefect
