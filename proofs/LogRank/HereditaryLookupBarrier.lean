import proofs.LogRank.CodedLookup
import proofs.LogRank.HereditaryParameters
import proofs.LogRank.GaloisMomentRows
import proofs.LogRank.SystematicMoments
import proofs.LogRank.SystematicLookupRank

/-! Whole-side XOR growth can persist on every large subset of the distinct
rows of a symmetric matrix, and separately on the columns. All coordinates
on the opposite side are retained when row profiles are compared. -/

namespace LogRank.HereditaryLookupBarrier

open Matrix LogRank.XorCoverProtocol LogRank.CodedLookup LogRank.UniversalCompletion
open LogRank.HereditaryParameters
open scoped Pointwise

abbrev Words (m : ℕ) := Fin (N m)
private theorem bits_pos (m : ℕ) : 0 < 8*u m := by
  change 0 < 8*((m+1)*2^m)
  positivity

private theorem choose_code (m : ℕ) :
    ∃ q ≤ d m, ∃ w : Words m → Row (Fin q), ShortSumInjective w (h m) ∧
      ∀ j, ∃ i, ∀ k, w i k = if k=j then 1 else 0 := by
  obtain ⟨v,hv⟩ := VandermondeRows.exists_binary_short_sum_code (8*u m) (h m) (bits_pos m)
  simpa [d,Fintype.card_prod] using systematic_short_sum v (h m) hv

noncomputable def width (m : ℕ) := (choose_code m).choose
abbrev Coords (m : ℕ) := Fin (width m)
abbrev Input (m : ℕ) := Words m ⊕ Coords m

noncomputable def code (m : ℕ) : Words m → Row (Coords m) :=
  (choose_code m).choose_spec.2.choose

theorem code_short (m : ℕ) : ShortSumInjective (code m) (h m) :=
  (choose_code m).choose_spec.2.choose_spec.1

theorem units (m : ℕ) : ∀ j, ∃ i, ∀ k, code m i k = if k=j then 1 else 0 :=
  (choose_code m).choose_spec.2.choose_spec.2

noncomputable abbrev family (K : Type*) [Zero K] [One K] (m : ℕ) := table K (code m)
noncomputable abbrev profiles (m : ℕ) := rows (family ℤ m)

private theorem coord_bound (m : ℕ) : Fintype.card (Coords m) ≤ d m := by
  simpa [Coords,width] using (choose_code m).choose_spec.1

theorem exact_rank (K : Type*) [Field K] (m : ℕ) : (family K m).rank = 2*width m := by
  simpa only [Coords,Fintype.card_fin] using systematic_rank K (code m) (units m)

/-- The full lookup matrix has a Boolean factorization with one positive
rectangle per rank dimension, even though its one-sided restrictions grow. -/
theorem positive_rectangles (m : ℕ) :
    ∃ L : Matrix (Input m) (Coords m ⊕ Coords m) ℤ,
    ∃ R : Matrix (Coords m ⊕ Coords m) (Input m) ℤ,
      FieldIndependent.Binary L ∧ FieldIndependent.Binary R ∧ family ℤ m = L*R :=
  unsigned_factor (code m)

theorem optimal_length {T : Type*} [Fintype T] (m : ℕ)
    (L : Matrix (Input m) T ℤ) (R : Matrix T (Input m) ℤ) (sign : T → Bool)
    (eqn : family ℤ m = L * OptimalSignedCompletion.signedRows sign R) :
    2*width m ≤ Fintype.card T := by
  simpa only [Coords,Fintype.card_fin] using systematic_signed_lower (code m) (units m) L R sign eqn

theorem dimension_bound (K : Type*) [Field K] (m : ℕ) : (family K m).rank ≤ 2*d m := by
  exact (rank_upper K (code m)).trans (Nat.mul_le_mul_left 2 (coord_bound m))

theorem many_profiles (m : ℕ) : N m ≤ (profiles m).card := by
  simpa only [Words,Fintype.card_fin] using
    many_rows (code m) (h m) (by change 0 < 2^m; positivity) (code_short m)

theorem protocol (m : ℕ) :
    ∃ p : Protocol (Input m) (Input m), p.cost ≤ (d m).log2+3 ∧
      ∀ x y, p.eval x y = family ℤ m x y := by
  apply short_protocol (code m) ((d m).log2+1)
  exact (Nat.add_le_add_right (coord_bound m) 1).trans Nat.lt_log2_self

/-- The entire ranges of short XOR sums expand even if the selected ambient
set omits most word rows or includes additional coordinate rows. -/
theorem restricted_growth (m : ℕ) (A : Finset (Row (Input m))) (ha : A ⊆ profiles m)
    (hd : 2^(7*u m) ≤ A.card) (t : ℕ) (ht : 2*t ≤ h m) :
    2^(u m*t) * (t • insert 0 A).card ≤ ((t • insert 0 A)+(t • insert 0 A)).card := by
  classical
  obtain ⟨T,hT,hAc,hAN⟩ := selected_words (code m) A ha
  apply hereditary_growth m (wordProfile (code m)) (word_short _ _ (code_short m)) T A _ t _ _ ht
  · rintro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hT i hi
  · exact hd.trans (hAc.trans (Nat.add_le_add_left (coord_bound m) _))
  · exact (by simpa only [Words,Fintype.card_fin] using hAN : A.card ≤ N m + Fintype.card (Coords m)).trans (Nat.add_le_add_left (coord_bound m) _)

/-- For every large row selection the estimate uses the actual real rank
after restriction. Its loss is measured even against the upper bound on the
real rank of the full matrix. -/
theorem restricted_barrier (m : ℕ) (A : Finset (Row (Input m))) (ha : A ⊆ profiles m)
    (hd : 2^(7*u m) ≤ A.card) (t k l : ℕ) (ht : 0 < t) (hl : (selected A).rank+1 ≤ 2^l)
    (hk : let S := t • insert (0 : Row (Input m)) A; (S+S).card ≤ 2^k * S.card) :
    (m+1)*(2*d m) ≤ 128*(12*k+t*l+4)^2 := by
  classical
  let B := 12*k+t*l+4
  have hu : h m ≤ u m := Nat.le_mul_of_pos_left _ (by omega)
  have half : u m ≤ 2*B := by
    by_cases short : 2*t ≤ h m
    · let S := t • insert (0 : Row (Input m)) A
      have pos : 0 < S.card := Finset.card_pos.mpr (Finset.Nonempty.nsmul (Finset.insert_nonempty _ _))
      have low := Nat.le_of_mul_le_mul_right ((restricted_growth m A ha hd t short).trans hk) pos
      have uk := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp low
      have le := Nat.le_mul_of_pos_right (u m) ht
      unfold B
      omega
    · have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hd.trans (selected_rank_lower A))
      have enough : 2^(m+1) ≤ 2^l := by
        apply le_trans _ hl
        change 2^(m+1) ≤ (selected A).rank+1
        rw [pow_succ]
        change 2^m ≤ u m at hu
        omega
      have lm := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp enough
      have sz := Nat.mul_le_mul lm (Nat.le_of_lt (Nat.lt_of_not_ge short))
      change (m+1)*h m ≤ 2*B
      calc (m+1)*h m ≤ l*(2*t) := sz
           _ = 2*(t*l) := by ring
           _ ≤ _ := by unfold B; omega
  calc (m+1)*(2*d m) = 32*(u m)^2 := by unfold d u; ring
       _ ≤ 32*(2*B)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left half _)
       _ = _ := by unfold B; ring

/-- Arbitrary constant loss for every selection above the same threshold. -/
theorem arbitrary_constant_loss (c m : ℕ) (hm : 128*c^2 ≤ m)
    (A : Finset (Row (Input m))) (ha : A ⊆ profiles m) (hd : 2^(7*u m) ≤ A.card)
    (t k l : ℕ) (ht : 0<t) (hl : (selected A).rank+1 ≤ 2^l)
    (hk : let S := t • insert (0 : Row (Input m)) A; (S+S).card ≤ 2^k*S.card) :
    c^2*(family ℝ m).rank < (12*k+t*l+4)^2 := by
  have pos : 0 < 2*d m := by
    change 0 < 2*(2*2^m*(8*((m+1)*2^m)))
    positivity
  have strict := Nat.mul_lt_mul_of_pos_right (show 128*c^2 < m+1 by omega) pos
  have e := strict.trans_le (restricted_barrier m A ha hd t k l ht hl hk)
  rw [Nat.mul_assoc] at e
  exact (Nat.mul_le_mul_left _ (dimension_bound ℝ m)).trans_lt (Nat.lt_of_mul_lt_mul_left e)

/-- Even an overlapping cover by up to 2^u one-sided cells leaves one cell
on which every choice of sumset parameters loses the prescribed factor. -/
theorem fixed_side_cover_barrier {J : Type*} [Fintype J] (c m : ℕ) (hm : 128*c^2 ≤ m)
    (C : J → Finset (Row (Input m))) (sub : ∀ j, C j ⊆ profiles m)
    (cover : ∀ a ∈ profiles m, ∃ j, a ∈ C j) (size : Fintype.card J ≤ 2^(u m)) :
    ∃ j, ∀ t k l : ℕ, 0<t → (selected (C j)).rank+1 ≤ 2^l →
      (let S := t • insert (0 : Row (Input m)) (C j); (S+S).card ≤ 2^k*S.card) →
      c^2*(family ℝ m).rank < (12*k+t*l+4)^2 := by
  obtain ⟨j,hj⟩ := exists_large_cover_member m (profiles m) C (many_profiles m) size cover
  exact ⟨j, fun t k l ht hl hk ↦ arbitrary_constant_loss c m hm (C j) (sub j) hj t k l ht hl hk⟩

/-- The actual restricted protocol is logarithmic in its own real rank on
every large cell, including the one in fixed_side_cover_barrier. -/
theorem cheap_on_every_large_cell (m : ℕ) (A : Finset (Row (Input m))) (ha : A ⊆ profiles m)
    (hd : 2^(7*u m) ≤ A.card) (l : ℕ) (hl : (selected A).rank+1 ≤ 2^l) :
    ∃ p : Protocol A (Input m), p.cost ≤ 2*l+2 ∧
      ∀ (a : A) y, p.eval a y = readBit ℤ (a.val y) := by
  have rmin := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hd.trans (selected_rank_lower A))
  have hu : h m ≤ u m := Nat.le_mul_of_pos_left _ (by omega)
  have dc : d m ≤ ((selected A).rank)^2 := by
    have e := Nat.mul_le_mul hu (show 8*u m ≤ 8*u m from le_rfl)
    have sq := Nat.pow_le_pow_left rmin 2
    change 2*h m*(8*u m) ≤ _
    nlinarith
  apply selected_protocol (code m) A ha (2*l)
  apply (Nat.add_le_add_right (coord_bound m) 1).trans
  rw [Nat.mul_comm 2 l,pow_mul]
  exact (show d m+1 ≤ ((selected A).rank+1)^2 by nlinarith).trans (Nat.pow_le_pow_left hl 2)

end LogRank.HereditaryLookupBarrier
