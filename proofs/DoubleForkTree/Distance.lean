import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Autoproofs.Distance

open SimpleGraph

structure Certificate {V : Type*} (G : SimpleGraph V) (d : V → V → ℕ) : Prop where
  diagonal : ∀ v, d v v = 0
  stepBound : ∀ x y z, G.Adj x y → d x z ≤ 1 + d y z
  descend : ∀ x z, x ≠ z → ∃ y, G.Adj x y ∧ d y z < d x z

theorem exactDistance {V : Type*} [Nonempty V] (G : SimpleGraph V) (d : V → V → ℕ)
    (h : Certificate G d) : G.Connected ∧ ∀ x z, G.dist x z = d x z := by
  have upper (x z : V) : ∃ p : G.Walk x z, p.length ≤ d x z := by
    induction k : d x z using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases hz : x = z
      · subst x; exact ⟨Walk.nil, Nat.zero_le _⟩
      · obtain ⟨y, hxy, hy⟩ := h.descend x z hz
        obtain ⟨q, hq⟩ := ih _ (k ▸ hy) _ rfl
        exact ⟨q.cons hxy, by rw [Walk.length_cons]; omega⟩
  have lower {x z : V} (p : G.Walk x z) : d x z ≤ p.length := by
    induction p with
    | nil => simp [h.diagonal]
    | @cons a b c hab q ih =>
      have := h.stepBound a b c hab
      rw [Walk.length_cons]
      omega
  have hc : G.Connected := ⟨fun x z => ⟨(upper x z).choose⟩⟩
  refine ⟨hc, fun x z => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := upper x z
    exact (G.dist_le p).trans hp
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x z
    exact hp ▸ lower p

end Autoproofs.Distance
