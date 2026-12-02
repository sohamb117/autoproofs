import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank-five optimal cubic expansions keep the eighteen ordinary pair matrices
disjoint from a six-dimensional local subspace. -/
namespace CubicSpanDisjoint

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An independent pair of extra generators outside S can be grouped with a
local block X when S together with those generators is disjoint from X. -/
theorem regroup (S P X : Submodule K V) (hp : Disjoint S P)
    (hx : Disjoint (S ⊔ P) X) : Disjoint S (X ⊔ P) := by
  rw [Submodule.disjoint_def]
  intro z hz hzp
  obtain ⟨x, hxs, p, hps, he⟩ := Submodule.mem_sup.mp hzp
  have hxin : x ∈ S ⊔ P := by
    rw [← add_sub_cancel_right x p, he]
    exact (S ⊔ P).sub_mem ((le_sup_left : S ≤ S ⊔ P) hz)
      ((le_sup_right : P ≤ S ⊔ P) hps)
  have hx0 := Submodule.disjoint_def.mp hx x hxin hxs
  rw [hx0, zero_add] at he
  exact Submodule.disjoint_def.mp hp z hz (he ▸ hps)

/-- If the nine-dimensional local block U contains a six-dimensional subspace
that the ordinary span misses, its intersection with U has dimension at most three. -/
theorem intersection_dim (S X U : Submodule K V) [FiniteDimensional K V]
    (hX : X ≤ U) (hd : Disjoint S X) (hx : 6 ≤ Module.finrank K X)
    (hu : Module.finrank K U ≤ 9) : Module.finrank K (S ⊓ U : Submodule K V) ≤ 3 := by
  let W := S ⊓ U
  have hdis : Disjoint W X := hd.mono_left inf_le_left
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W X
  rw [hdis.eq_bot, finrank_bot, add_zero] at hsum
  have hle : W ⊔ X ≤ U := sup_le inf_le_right hX
  have dimle := Submodule.finrank_mono hle
  rw [hsum] at dimle
  change Module.finrank K W ≤ 3
  omega

#print axioms regroup
#print axioms intersection_dim
end CubicSpanDisjoint
