import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The squared sum of all pair characters on a sign cube has only
constant, degree-two and degree-four terms. Calibrating the first two
leaves an explicit residual on precisely the four-element supports.
For at least four coordinates and nonzero σ, the all-positive assignment gives
a nonzero residual, so the real-valued model takes a value outside {0, 1}.
The result identifies which part of the Boolean identity this model violates. -/

namespace LogRank.QuarticPairResidual

open Finset
variable {I : Type*}

noncomputable def layer (z : I → ℝ) (s : Finset I) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t,z i

private theorem add_one (z : I → ℝ) {a : I} {s : Finset I} [DecidableEq I]
    (fresh : a ∉ s) (k : ℕ) :
    layer z (insert a s) (k+1) = layer z s (k+1) + z a * layer z s k := by
  classical
  have pairwise : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
    rw [disjoint_left]
    intro t ht h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact fresh ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
  unfold layer
  rw [powersetCard_succ_insert fresh, sum_union pairwise, mul_sum]
  congr 1
  rw [sum_image]
  · apply sum_congr rfl
    intro t ht
    exact prod_insert (fun h ↦ fresh ((mem_powersetCard.mp ht).1 h))
  · intro t ht v hv same
    have out {w : Finset I} (hw : w ∈ s.powersetCard k) : a ∉ w :=
      fun h ↦ fresh ((mem_powersetCard.mp hw).1 h)
    simpa [out ht,out hv] using congrArg (fun w : Finset I ↦ w.erase a) same

private theorem zero_layer (z : I → ℝ) (s : Finset I) : layer z s 0 = 1 := by
  simp [layer]

private theorem identities (z : I → ℝ) (sq : ∀ i, z i^2=1) (s : Finset I) :
    (layer z s 1)^2 = (s.card:ℝ)+2*layer z s 2 ∧
    layer z s 1 * layer z s 2 = ((s.card:ℝ)-1)*layer z s 1+3*layer z s 3 ∧
    (layer z s 2)^2 = (s.card.choose 2:ℝ)+2*((s.card:ℝ)-2)*layer z s 2+6*layer z s 4 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have emp (k : ℕ) : (∅ : Finset I).powersetCard (k+1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      norm_num [layer,emp]
  | @insert a s fresh ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    simp only [show 4=3+1 by rfl, add_one z fresh 3, add_one z fresh 2,
      add_one z fresh 1, add_one z fresh 0, zero_layer, mul_one, card_insert_of_not_mem fresh,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    constructor
    · nlinarith only [h1,sq a]
    constructor
    · nlinarith only [h2,congrArg (fun t : ℝ ↦ t * layer z s 1) (sq a),
        congrArg (fun t : ℝ ↦ z a * t) h1]
    · nlinarith only [h3,congrArg (fun t : ℝ ↦ 2*z a*t) h2,h1,
        congrArg (fun t : ℝ ↦ t*(layer z s 1)^2) (sq a)]

/-- Ordered pairs of distinct edges that meet give the coefficient
2(m−2); disjoint edge pairs give coefficient 6 on every four-set. -/
theorem pair_square (z : I → ℝ) (sq : ∀ i, z i^2=1) (s : Finset I) :
    (layer z s 2)^2 = (s.card.choose 2:ℝ)+2*((s.card:ℝ)-2)*layer z s 2+6*layer z s 4 :=
  (identities z sq s).2.2

/-- The Boolean idempotence defect of the calibrated pair-character model. -/
theorem residual (z : I → ℝ) (sq : ∀ i, z i^2=1) (s : Finset I) (p σ : ℝ)
    (variance : σ^2*(s.card.choose 2:ℝ)=p*(1-p))
    (skew : 2*p-1=2*((s.card:ℝ)-2)*σ) :
    (p-σ*layer z s 2)^2 - (p-σ*layer z s 2) = 6*σ^2*layer z s 4 := by
  nlinarith only [variance, congrArg (fun t : ℝ ↦ σ*layer z s 2*t) skew,
    congrArg (fun t : ℝ ↦ σ^2*t) (pair_square z sq s)]

end LogRank.QuarticPairResidual
