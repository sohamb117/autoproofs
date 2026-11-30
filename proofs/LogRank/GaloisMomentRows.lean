import Mathlib.FieldTheory.Finite.GaloisField
import proofs.LogRank.HereditaryXorGrowth
import proofs.LogRank.VandermondeRows

/-! A binary row family on exactly 2^s indices with unique sums of up to h rows. -/

namespace LogRank.VandermondeRows

open LogRank.XorCoverProtocol

/-- The finite field of order 2^s supplies 2^s codewords with 2hs binary coordinates. -/
theorem exists_binary_short_sum_code (s h : ℕ) (hs : 0 < s) :
    ∃ w : Fin (2^s) → (Fin (2*h) × Fin s → ZMod 2), ShortSumInjective w h := by
  classical
  let F := GaloisField 2 s
  letI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 s hs.ne'
  have hdim : Module.finrank (ZMod 2) F = s := GaloisField.finrank 2 hs.ne'
  let e : Fin (2^s) ≃ F := (Fintype.equivFinOfCardEq hcard).symm
  let w (i : Fin (2^s)) := encode F h (e i)
  have hw : ShortSumInjective w h := by
    intro U V hU hV he
    apply Finset.map_injective e.toEmbedding
    apply encode_sum_injective F h (U.map e.toEmbedding) (V.map e.toEmbedding)
    · simpa only [Finset.card_map] using hU
    · simpa only [Finset.card_map] using hV
    · simpa only [Finset.sum_map] using he
  have hex : ∃ f : Fin (2^s) → (Fin (2*h) × Fin (Module.finrank (ZMod 2) F) → ZMod 2),
      ShortSumInjective f h := ⟨w,hw⟩
  rw [hdim] at hex
  exact hex

end LogRank.VandermondeRows
