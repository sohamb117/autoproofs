import proofs.MatrixMultiplicationRank.RestrictionCuts
import MatrixMultiplicationLowerBound25

namespace RectangularCutBridge
open RestrictionCuts
variable {F : Type} [Field F]

private def pairing {X Y : Type} [Fintype X] [Fintype Y] (a : X → Y → F) :
    Matrix X Y F →ₗ[F] F where
  toFun m := ∑ i : X × Y, a i.1 i.2 * m i.1 i.2
  map_add' m n := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' k m := by simp [Finset.mul_sum, mul_left_comm]

private theorem realizes {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (a : T → X → Y → F) (b : T → Y → Z → F) (c : T → Z → X → F)
    (h : Rect a b c) (m : Matrix X Y F) (n : Matrix Y Z F) :
    m * n = ∑ t, (pairing (a t) m * pairing (b t) n) • (fun x z => c t z x : Matrix X Z F) := by
  classical
  ext x z
  symm
  rw [Matrix.sum_apply]
  change (∑ t, ((∑ i : X × Y, a t i.1 i.2 * m i.1 i.2) *
    ∑ j : Y × Z, b t j.1 j.2 * n j.1 j.2) * c t z x) = _
  calc
    _ = ∑ t, ∑ i : X × Y, ∑ j : Y × Z,
        (a t i.1 i.2 * b t j.1 j.2 * c t z x) * (m i.1 i.2 * n j.1 j.2) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : X × Y, ∑ j : Y × Z,
        (∑ t, a t i.1 i.2 * b t j.1 j.2 * c t z x) * (m i.1 i.2 * n j.1 j.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      unfold Rect at h
      simp_rw [h]
      simp [Fintype.sum_prod_type, ite_and, ite_mul, Finset.sum_ite_irrel,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.mul_apply]

theorem lower_233 : Lower F (Fin 2) (Fin 3) (Fin 3) 15 := by
  classical
  intro T _ A B C h
  let e := (Fintype.equivFin T).symm
  have rot : Rect (fun i => C (e i)) (fun i => A (e i)) (fun i => B (e i)) := by
    intro x y p q r s
    calc
      _ = ∑ i, A (e i) p q * B (e i) r s * C (e i) x y := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ t, A t p q * B t r s * C t x y :=
        e.sum_comp (fun t => A t p q * B t r s * C t x y)
      _ = _ := by simpa [and_assoc,and_left_comm,and_comm] using h p q r s x y
  have low := MatrixMultiplicationLowerBound.matrix_algorithm_rank_strict (by decide : 0 < 3)
    (fun i => pairing (C (e i))) (fun i => pairing (A (e i)))
    (fun i x z => B (e i) z x) (realizes _ _ _ rot)
  omega

theorem lower_133 : Lower F (Fin 1) (Fin 3) (Fin 3) 9 := by
  classical
  intro T _ A B C h
  let L : Matrix (Fin 3 × Fin 3) T F := fun i t => B t i.1 i.2
  let R : Matrix T (Fin 3 × Fin 3) F := fun t j => A t 0 j.1 * C t j.2 0
  have id : L * R = 1 := by
    ext ⟨p,q⟩ ⟨y,r⟩
    rw [Matrix.mul_apply]
    change (∑ t, B t p q * (A t 0 y * C t r 0)) = _
    calc
      _ = ∑ t, A t 0 y * B t p q * C t r 0 := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [h]
        by_cases he : y = p <;> by_cases hf : q = r <;>
          simp_all [Matrix.one_apply,Prod.mk.injEq,eq_comm]
  have bound := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  simpa [id] using bound

theorem independent_cut_24 {T : Type} [Fintype T] [DecidableEq T]
    (e : Fin 1 ↪ Fin 3) (f : Fin 2 ↪ Fin 3) (different : ∀ x y, e x ≠ f y)
    (A B C : T → TensorDefect.M (Fin 3) F) (h : TensorDefect.Formula A B C)
    (deleted : Finset T) (ind : LinearIndependent F (fun t : deleted => B t.1))
    (outside : ∀ t, t ∉ deleted → ∀ u j k v, A t (f u) j * C t k (e v) = 0) :
    24 ≤ Fintype.card T :=
  independent_separator_bound e f different A B C h deleted ind outside 9 15 lower_133 lower_233

#print axioms lower_133
#print axioms lower_233
#print axioms independent_cut_24
end RectangularCutBridge
