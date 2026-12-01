import proofs.LogRank.HigherSignMoments
import proofs.LogRank.StandardMonomialBasis

/-! If consecutive sign product ranks coincide, the common rank already
counts all normalized column directions. -/

namespace LogRank.MomentPlateau

open Finset Matrix BooleanMomentSpace NormalizedSignMoments HigherSignMoments StandardMonomialBasis

noncomputable section

variable {I X Y : Type*} [Fintype I] [Fintype Y]

/-- A plateau in a Boolean Hilbert function exhausts all realized
profiles. Every larger selected monomial would have a divisor in the
absent degree-(d+1) layer. -/
theorem profiles_of_degree_plateau [DecidableEq I] (p : Y → Finset I) (d : ℕ)
    (plateau : Module.finrank ℝ (degreeSpace p (d+1)) = Module.finrank ℝ (degreeSpace p d)) :
    (univ.image p).card = Module.finrank ℝ (degreeSpace p d) := by
  classical
  have layer := layer_count p d
  rw [plateau,Nat.sub_self,card_eq_zero] at layer
  have small (a : Finset I) (ha : a ∈ family p) : a.card≤d := by
    by_contra! large
    obtain ⟨b,sub,size⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt large)
    have hb : b ∈ (family p).filter (fun s ↦ s.card=d+1) := mem_filter.mpr ⟨down_closed p sub ha,size⟩
    rw [layer] at hb
    exact not_mem_empty _ hb
  have all : (family p).filter (fun s ↦ s.card≤d) = family p := filter_eq_self.mpr small
  have count := degree_count p d
  rw [all,card_family] at count
  exact count

variable [Fintype X]

/-- For every anchor, the common consecutive rank is the exact number
of normalized sign directions. -/
theorem directions [DecidableEq X] (S : Matrix X Y ℝ) (x₀ : X)
    (signs : ∀ x y,(S x y)^2=1) (d : ℕ) (plateau : (raw S (d+1)).rank = (raw S d).rank) :
    (univ.image (points S x₀)).card = (raw S d).rank := by
  have eqn (k) := degree_rank S x₀ signs k
  exact (profiles_of_degree_plateau (points S x₀) d ((eqn _).trans (plateau.trans (eqn _).symm))).trans (eqn _)

private theorem sign_cases {a : ℝ} (h : a^2=1) : a=1 ∨ a= -1 := by
  have prod : (a-1)*(a+1)=0 := by nlinarith
  rcases mul_eq_zero.mp prod with e|e <;> [left;right] <;> linarith

/-- The choice of sign on the anchor and the normalized direction
determine the original column. -/
theorem columns_le_directions [DecidableEq X] (S : Matrix X Y ℝ) (x₀ : X)
    (signs : ∀ x y,(S x y)^2=1) :
    (univ.image S.col).card ≤ 2*(univ.image (points S x₀)).card := by
  classical
  let D := univ.image (points S x₀)
  let decode (z : Bool × Finset X) (x : X) : ℝ :=
    (if z.1 then 1 else -1)*(if x∈z.2 then -1 else 1)
  have covers : univ.image S.col ⊆ ((univ : Finset Bool) ×ˢ D).image decode := by
    intro v hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨(decide (S x₀ y=1),points S x₀ y),mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩,?_⟩
    funext x
    rcases sign_cases (signs x₀ y) with a|a <;> rcases sign_cases (signs x y) with b|b <;>
      norm_num [decode,points,profile,Matrix.col_apply,a,b]
  exact (card_le_card covers).trans (card_image_le.trans_eq (by simp [D]))

/-- A plateau in observable raw product ranks bounds all original sign
columns by twice the common rank. -/
theorem columns (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (d : ℕ) (plateau : (raw S (d+1)).rank = (raw S d).rank) :
    (univ.image S.col).card ≤ 2*(raw S d).rank := by
  classical
  exact (columns_le_directions S x₀ signs).trans_eq (congrArg (2*·) (directions S x₀ signs d plateau))

end
end LogRank.MomentPlateau
