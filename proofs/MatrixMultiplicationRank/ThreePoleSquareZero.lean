import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Multiplication in the three-dimensional unital algebra with a two-dimensional
square-zero radical. It has bilinear rank at least five over every field. -/
namespace ThreePoleSquareZero

variable {F : Type*} [Field F]
abbrev V (F : Type*) := Fin 3 → F

def mul (x y : V F) : V F :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0]

def form (a x : V F) : F := a 0 * x 0 + a 1 * x 1 + a 2 * x 2

/-- Multiplication by any element of the form 1+u is onto. -/
theorem unit_surjective (u v : F) : Function.Surjective (mul ![1, u, v]) := by
  intro z
  refine ⟨![z 0, z 1 - u * z 0, z 2 - v * z 0], ?_⟩
  funext i
  fin_cases i <;> simp [mul]

/-- Any finite list of first-input forms separating points on the radical
contains two that vanish at a common unit. -/
theorem two_killed (r : Nat) (A : Fin r → V F)
    (separates : ∀ u v : F, (∀ t, form (A t) ![0, u, v] = 0) → u = 0 ∧ v = 0) :
    ∃ (p q : Fin r) (u v : F), p ≠ q ∧
      form (A p) ![1, u, v] = 0 ∧ form (A q) ![1, u, v] = 0 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, A p 1 ≠ 0 := by
    by_contra! hn
    have h := separates 1 0 (fun t => by simp [form, hn t])
    exact one_ne_zero h.1
  let d := fun q => A p 1 * A q 2 - A p 2 * A q 1
  obtain ⟨q, hq⟩ : ∃ q, d q ≠ 0 := by
    by_contra! hn
    apply hp
    apply (separates (-A p 2) (A p 1) ?_).2
    intro t
    calc
      form (A t) ![0, -A p 2, A p 1] = d t := by simp [form, d]; ring
      _ = 0 := hn t
  have hpq : p ≠ q := by
    rintro rfl
    exact hq (by simp [d, mul_comm])
  refine ⟨p, q, (A p 2 * A q 0 - A p 0 * A q 2) / d q,
    (A p 0 * A q 1 - A p 1 * A q 0) / d q, hpq, ?_, ?_⟩ <;>
    simp [form] <;> field_simp [hq] <;> dsimp [d] <;> ring

/-- Every bilinear formula for square-zero multiplication needs at least five
products. Two terms disappear at a unit, whose slice still has rank three. -/
theorem rank_ge_five {r : Nat} (A B C : Fin r → V F)
    (h : ∀ x y, mul x y = ∑ t, (form (A t) x * form (B t) y) • C t) : 5 ≤ r := by
  classical
  have sep (u v : F) (hz : ∀ t, form (A t) ![0, u, v] = 0) : u = 0 ∧ v = 0 := by
    have e := h ![0, u, v] ![1, 0, 0]
    simp_rw [hz, zero_mul, zero_smul, Finset.sum_const_zero] at e
    exact ⟨by simpa [mul] using congrFun e 1, by simpa [mul] using congrFun e 2⟩
  obtain ⟨p, q, u, v, hpq, hp, hq⟩ := two_killed r A sep
  let keep := (Finset.univ.erase p).erase q
  let generators := keep.image C
  let S := Submodule.span F (generators : Set (V F))
  have top : S = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨y, rfl⟩ := unit_surjective u v z
    rw [h]
    apply Submodule.sum_mem
    intro t _
    by_cases ht : t = p
    · subst t; simp [hp]
    by_cases ht' : t = q
    · subst t; simp [hq]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_image.mpr ⟨t, by simp [keep, ht, ht'], rfl⟩
  have dim : Module.finrank F S ≤ generators.card :=
    finrank_span_finset_le_card generators
  rw [top, finrank_top, Module.finrank_fin_fun] at dim
  have limit := dim.trans (Finset.card_image_le (s := keep) (f := C))
  have hqmem : q ∈ Finset.univ.erase p := by simpa using hpq.symm
  simp only [keep, Finset.card_erase_of_mem hqmem, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_fin] at limit
  omega

#print axioms unit_surjective
#print axioms two_killed
#print axioms rank_ge_five
end ThreePoleSquareZero
