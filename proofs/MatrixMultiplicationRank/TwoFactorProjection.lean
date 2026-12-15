import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TwoFactorProjection
variable {F I J K : Type*} [Field F]

/-- A nonzero corner and a zero opposite row allow the removal of one product
when taking the complementary subtensor. -/
theorem drop_product {n : Nat}
    (T : Option I → Option J → K → F)
    (v : Option I → Fin (n+1) → F) (w : Option J → Fin (n+1) → F)
    (u : K → Fin (n+1) → F)
    (sum_T : ∀ i j k, T i j k = ∑ t, v i t * w j t * u k t)
    (hz : ∀ j k, T none (some j) k = 0) (hn : ∃ k, T none none k ≠ 0) :
    ∃ (a : I → Fin n → F) (b : J → Fin n → F) (c : K → Fin n → F),
      ∀ i j k, T (some i) (some j) k = ∑ t, a i t * b j t * c k t := by
  classical
  obtain ⟨k0, hk⟩ := hn
  obtain ⟨s, hs⟩ : ∃ s, v none s ≠ 0 := by
    by_contra! h
    apply hk
    simp [sum_T,h]
  let q (i : I) := v (some i) s / v none s
  let f (i : I) (t : Fin (n+1)) := v (some i) t - q i * v none t
  refine ⟨fun i t => f i (s.succAbove t), fun j t => w (some j) (s.succAbove t),
    fun k t => u k (s.succAbove t), ?_⟩
  intro i j k
  have e : T (some i) (some j) k = ∑ t, f i t * w (some j) t * u k t := by
    calc
      _ = T (some i) (some j) k - q i * T none (some j) k := by simp [hz]
      _ = _ := by
        rw [sum_T,sum_T,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro t _
        dsimp [f]
        ring
  have tzero : f i s = 0 := by dsimp [f,q]; field_simp
  rw [e,Fin.sum_univ_succAbove _ s]
  simp [tzero]

#print axioms drop_product
end TwoFactorProjection
