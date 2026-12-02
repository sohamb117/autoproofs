import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MatrixRank.DyadicApartments

/-- For a marked product, the indices range over the nonzero entries of
each of its three arrows. The shifts of their valuations must sum to zero. -/
theorem rescalable_iff_triples {I J K : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : I → ℝ) (B : J → ℝ) (C : K → ℝ) :
    (∃ x y : ℝ, (∀ i, 0 ≤ A i + x) ∧ (∀ j, 0 ≤ B j + y) ∧
      (∀ k, 0 ≤ C k - x - y)) ↔
      ∀ i j k, 0 ≤ A i + B j + C k := by
  constructor
  · rintro ⟨x, y, hA, hB, hC⟩ i j k
    linarith [hA i, hB j, hC k]
  · intro h
    obtain ⟨i₀, _, hA⟩ := Finset.exists_min_image Finset.univ A Finset.univ_nonempty
    obtain ⟨j₀, _, hB⟩ := Finset.exists_min_image Finset.univ B Finset.univ_nonempty
    refine ⟨-A i₀, -B j₀, ?_, ?_, ?_⟩
    · intro i
      linarith [hA i (Finset.mem_univ i)]
    · intro j
      linarith [hB j (Finset.mem_univ j)]
    · intro k
      linarith [h i₀ j₀ k]

/-- A nonzero matrix coefficient, oriented from its source basis vector
to its target basis vector in the disjoint union of the three vertex bases. -/
structure Entry (V : Type*) where
  valuation : ℝ
  source : V
  target : V

def adjusted {V : Type*} (w : V → ℝ) (e : Entry V) : ℝ :=
  e.valuation + w e.target - w e.source

def interpolate {V : Type*} (w₀ w₁ : V → ℝ) (t : ℝ) (v : V) : ℝ :=
  (1 - t) * w₀ v + t * w₁ v

theorem adjusted_interpolate {V : Type*} (w₀ w₁ : V → ℝ) (t : ℝ) (e : Entry V) :
    adjusted (interpolate w₀ w₁ t) e =
      (1 - t) * adjusted w₀ e + t * adjusted w₁ e := by
  unfold adjusted interpolate
  ring

/-- The weights admitting real valuation shifts for one term form a convex
set in a product of three fixed apartments. -/
def fits {V I J K : Type*} (A : I → Entry V) (B : J → Entry V)
    (C : K → Entry V) (w : V → ℝ) : Prop :=
  ∃ x y : ℝ, (∀ i, 0 ≤ adjusted w (A i) + x) ∧
    (∀ j, 0 ≤ adjusted w (B j) + y) ∧ (∀ k, 0 ≤ adjusted w (C k) - x - y)

theorem fits_interpolate {V I J K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (A : I → Entry V) (B : J → Entry V)
    (C : K → Entry V) {w₀ w₁ : V → ℝ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : fits A B C w₀) (h₁ : fits A B C w₁) :
    fits A B C (interpolate w₀ w₁ t) := by
  unfold fits at *
  rw [rescalable_iff_triples] at h₀ h₁ ⊢
  intro i j k
  simp only [adjusted_interpolate]
  have hl := mul_nonneg (sub_nonneg.mpr ht₁) (h₀ i j k)
  have hr := mul_nonneg ht₀ (h₁ i j k)
  linarith only [hl, hr]

#print axioms rescalable_iff_triples
#print axioms fits_interpolate
end MatrixRank.DyadicApartments
