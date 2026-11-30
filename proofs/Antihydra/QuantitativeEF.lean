import proofs.Antihydra.QuantitativeCover
import proofs.Antihydra.QuantitativeOrder
import proofs.Antihydra.QuantitativeLog
import proofs.Antihydra.QuantitativeLayers

namespace Antihydra.QuantitativeEF

open Finset QuantitativeWindows QuantitativeCover QuantitativeRounding QuantitativeOrder
open QuantitativeArithmetic QuantitativeLog

/-- Maximum coordinate norm at the finite place p. -/
noncomputable def finiteMax {r : ℕ} (p : ℕ) (x : Fin (r+1) → ℕ) : ℚ :=
  univ.sup' univ_nonempty (fun i => padicNorm p (x i))

/-- When x₀ is maximal and at least one coordinate is a pure 2,3-unit,
    this is the rational projective height: all other place norms equal one. -/
noncomputable def projectiveHeight {r : ℕ} (x : Fin (r+1) → ℕ) : ℚ :=
  (x 0 : ℚ) * finiteMax 2 x * finiteMax 3 x

private noncomputable def sumAtTwo {r : ℕ} (x : Fin (r+1) → ℕ) : Fin (r+1) → ℚ :=
  Fin.cases (padicNorm 2 (∑ i, x i : ℕ)) (fun j => padicNorm 2 (x j.succ))

/-- Coordinate forms at infinity and 3. At 2 the first form is the sum and
    the others are coordinates. Each is divided by the original local maximum. -/
noncomputable def localRatio {r : ℕ} (x : Fin (r+1) → ℕ) (i : Index (r+1)) : ℚ :=
  ![(x i.2 : ℚ)/(x 0), sumAtTwo x i.2 / finiteMax 2 x,
    padicNorm 3 (x i.2) / finiteMax 3 x] i.1

private def Admissible {d : ℕ} (e : Index d → ℝ) : Prop :=
  (∀ i, e i ≤ 0) ∧ (∑ i, e i) = -(d:ℝ)-1/32

private def VectorConditions {r : ℕ} (x : Fin (r+1) → ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, x i ≤ x 0) ∧ (∃ i a b, x i = 2^a*3^b) ∧
  0 < Real.log (projectiveHeight x : ℝ)

private def satisfies {r : ℕ} (e : Index (r+1) → ℝ) (x : Fin (r+1) → ℕ) : Prop :=
  ∀ i, Real.log (localRatio x i : ℝ) ≤ e i*Real.log (projectiveHeight x : ℝ)

private def Exceptional {d : ℕ} (x : Fin d → ℕ) : Prop :=
  ∃ s : Finset (Fin d), s.Nonempty ∧ (∑ i ∈ s, x i) = 0

private def Classified {r : ℕ} (J : Finset ℕ) (a : ℕ → ℝ) (x : Fin (r+1) → ℕ) : Prop :=
  let g := Real.log (projectiveHeight x : ℝ)
  Exceptional x ∨ g < efInitial (r+1) ∨
    ∃ i ∈ J, a i ≤ g ∧ g ≤ efWidth (r+1)*a i

/-- Rational, positive-integer specialization of Evertse--Ferretti,
    Corollary 1.3 and (1.7), with S = {∞,2,3}, ε = 1/32 and the fixed
    coordinate/sum systems above. The interval endpoints here are logarithms.
    Only the existence of a vanishing nonempty subset sum is retained for
    the exceptional subspace; no effectiveness assumption on the intervals is used. -/
def RationalIntervalTheorem : Prop := ∀ (r : ℕ), 0 < r → ∀ e : Index (r+1) → ℝ,
  Admissible e → ∃ (J : Finset ℕ) (a : ℕ → ℝ), (J.card:ℝ) ≤ efIntervals (r+1) ∧
    ∀ x : Fin (r+1) → ℕ, VectorConditions x → satisfies e x → Classified J a x

private abbrev Profiles (r : ℕ) :=
  {q : OrderedProfile r (order r) // Admissible (exponent q.val)}

private noncomputable instance (r : ℕ) : Fintype (Profiles r) := by
  classical
  infer_instance

private theorem profile_count (r : ℕ) : Fintype.card (Profiles r) ≤ 2^(4000*(r+1)) := by
  classical
  have h := Fintype.card_le_of_injective (fun p : Profiles r => p.val) Subtype.val_injective
  exact h.trans (by simpa only [Nat.card_eq_fintype_card] using orderedProfile_count r (order r))

private theorem classify_window {r n : ℕ} (hr : 0 < r) (hn : 64 ≤ n)
    (hcard : (offsets n).card = r)
    (J : Profiles r → Finset ℕ) (a : Profiles r → ℕ → ℝ)
    (covered : ∀ (q : Profiles r) x, VectorConditions x → satisfies (exponent q.val.val) x →
      Classified (J q) (a q) x) :
    Real.log (QuantitativeArithmetic.height n : ℝ) < efInitial (r+1) ∨
    ∃ q : Profiles r, ∃ i ∈ J q, a q i ≤ Real.log (QuantitativeArithmetic.height n : ℝ) ∧
      Real.log (QuantitativeArithmetic.height n : ℝ) ≤ efWidth (r+1)*a q i := by
  subst r
  let k := (offsets n).card
  have bounds := scoreBounds hn hr
  let prof := roundedProfile (order k) (score n) bounds (score_ordered n)
  have he := exponent_spec (Nat.succ_pos k) (score n) (fun i => (bounds i).2) (scoreSum hn hr)
  let q : Profiles k := ⟨prof,fun i => (he.1 i).2,he.2⟩
  have positive : 0 < Real.log (QuantitativeArithmetic.height n : ℝ) := by
    have hl := (logHeightBounds hn hr).1
    have npos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    linarith
  have cond : VectorConditions (coordinate n) := by
    refine ⟨coordinate_pos n,coordinate_le_first n,?_,positive⟩
    let i : Fin (offsets n).card := ⟨0,hr⟩
    exact ⟨i.succ,time n i,2*n-1-time n i,rfl⟩
  have sat : satisfies (exponent q.val.val) (coordinate n) := by
    intro i
    exact (div_le_iff₀ positive).mp ((he.1 i).1)
  rcases covered q _ cond sat with exc | low | ⟨i,hi,hl,hu⟩
  · obtain ⟨s,hs,zero⟩ := exc
    exact False.elim ((positive_subsum (coordinate n) (coordinate_pos n) s hs).ne' zero)
  · exact Or.inl low
  · exact Or.inr ⟨q,i,hi,hl,hu⟩

/-- Explicitly instantiate the published specialization for every admissible
    rounded exponent profile and for every window of the seed. -/
noncomputable def coverFromEF (E : RationalIntervalTheorem)
    (r : ℕ) (hr : 0 < r) : HeightCover r := by
  classical
  let P := Profiles r
  let enc : P ≃ Fin (Fintype.card P) := Fintype.equivFin _
  have systems (q : P) := E r hr (exponent q.val.val) q.property
  choose J a hcount cover using systems
  let labels := Finset.range (Fintype.card P)
  let J' (p : ℕ) := if h:p < Fintype.card P then J (enc.symm ⟨p,h⟩) else ∅
  let a' (p i : ℕ) := if h:p < Fintype.card P then a (enc.symm ⟨p,h⟩) i else 0
  let g (j : ℕ) := Real.log (QuantitativeArithmetic.height (2^j) : ℝ)
  apply HeightCover.ofEF hr labels J' a' g
  · simpa [labels] using profile_count r
  · intro p hp
    have h : p < Fintype.card P := Finset.mem_range.mp hp
    simpa only [J',dif_pos h] using hcount (enc.symm ⟨p,h⟩)
  · intro j hj h
    have hn : (2:ℕ)^6 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    have hc : (offsets (2^j)).card = r := (windowCard j).trans h
    simpa only [g,Nat.cast_pow,Nat.cast_ofNat] using logHeightBounds hn (hc.symm ▸ hr)
  · intro j hj h
    have hn : (2:ℕ)^6 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    have hc : (offsets (2^j)).card = r := (windowCard j).trans h
    rcases classify_window hr hn hc J a cover with low | ⟨q,i,hi,hl,hu⟩
    · exact Or.inl low
    · have hlabel : (enc q).val ∈ labels := Finset.mem_range.mpr (enc q).isLt
      have key (h : (enc q).val < Fintype.card P) : enc.symm ⟨(enc q).val,h⟩ = q :=
        enc.symm_apply_apply q
      refine Or.inr ⟨(enc q).val,hlabel,i,?_,?_⟩
      · simpa only [J',dif_pos (enc q).isLt,key] using hi
      · simpa only [a',dif_pos (enc q).isLt,key,g] using And.intro hl hu

/-- The exact sparse-window budget, with the published rational interval
    theorem as the sole external input. -/
theorem seed_budget_of_EvertseFerretti (E : RationalIntervalTheorem) (K L : ℕ) :
    (sparse K L).card ≤ budget K :=
  budget_of_height_covers (fun r hr => ⟨coverFromEF E r hr⟩) K L

theorem seed_loglog_of_EvertseFerretti (E : RationalIntervalTheorem)
    {N : ℕ} (hN : 1 ≤ N) (large : 40002 ≤ Nat.log 2 (Nat.log 2 N)) :
    Nat.log 2 (Nat.log 2 N) * Nat.log 2 N ≤ 40000*evens N :=
  seed_loglog_from_budget (seed_budget_of_EvertseFerretti E) hN large

/-- All positive prefixes, with a stronger asymptotic coefficient. -/
theorem seed_layer_loglog_of_EvertseFerretti (E : RationalIntervalTheorem)
    {N : ℕ} (hN : 1 ≤ N) :
    Nat.log 2 (Nat.log 2 N) * Nat.log 2 N ≤ 10000*evens N + 40000*Nat.log 2 N :=
  QuantitativeLayers.seed_layer_loglog_from_budget (seed_budget_of_EvertseFerretti E) hN

#print axioms seed_budget_of_EvertseFerretti
#print axioms seed_loglog_of_EvertseFerretti
#print axioms seed_layer_loglog_of_EvertseFerretti

end Antihydra.QuantitativeEF
