import proofs.LogRank.BasisErrorPatterns
import Mathlib.Data.Nat.Log

/-! Bounds for the size of a finite down-set from its low-degree and
higher-degree layers. A single large member forces every subset of the
prescribed size to occur. -/

namespace LogRank.HigherMomentCount

open Finset BasisErrorPatterns

variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
/-- All d-element subsets of any member contribute to the degree-d layer. -/
theorem member_lt (F : Finset (Finset I)) (down : ∀ a∈F, ∀ b⊆a, b∈F)
    (d H B : ℕ) (cap : (F.filter (fun a ↦ a.card=d)).card ≤ H) (threshold : H < B.choose d) :
    ∀ a∈F, a.card < B := by
  intro a ha
  by_contra! large
  have subsets : a.powersetCard d ⊆ F.filter (fun b ↦ b.card=d) := by
    intro b hb
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
    exact mem_filter.mpr ⟨down a ha b sub,sz⟩
  have size := card_le_card subsets
  rw [card_powersetCard] at size
  exact (not_le_of_gt threshold) ((Nat.choose_le_choose d large).trans (size.trans cap))

/-- The binomial volume bounds any family with bounded support and
bounded member size, without a closure hypothesis. -/
theorem bounded_volume (S : Finset I) (F : Finset (Finset I)) (k : ℕ)
    (supported : ∀ a∈F, a⊆S) (small : ∀ a∈F, a.card≤k) :
    F.card ≤ volume S.card k := by
  have inside : F ⊆ (range (k+1)).biUnion (fun d ↦ S.powersetCard d) := by
    intro a ha
    exact mem_biUnion.mpr ⟨a.card,mem_range.mpr (Nat.lt_succ_of_le (small a ha)),
      mem_powersetCard.mpr ⟨supported a ha,rfl⟩⟩
  apply ((card_le_card inside).trans card_biUnion_le).trans
  simp [volume,card_powersetCard]

/-- The empty member and all active singletons are distinct, so r low
members allow at most r−1 active coordinates in a nonempty down-set. -/
theorem count (F : Finset (Finset I)) (down : ∀ a∈F, ∀ b⊆a, b∈F)
    (r d H B : ℕ) (low : (F.filter (fun a ↦ a.card≤1)).card ≤ r)
    (cap : (F.filter (fun a ↦ a.card=d)).card ≤ H) (threshold : H < B.choose d)
    (positive : 0<B) : F.card ≤ r^(B-1) := by
  by_cases populated : F.Nonempty
  · let S := F.biUnion id
    have supported : ∀ a∈F, a⊆S := fun a ha i hi ↦ mem_biUnion.mpr ⟨a,ha,hi⟩
    obtain ⟨a,ha⟩ := populated
    let singleton (i : I) : Finset I := {i}
    have inject : Function.Injective singleton := by
      intro i j h
      exact singleton_inj.mp h
    have none : (∅ : Finset I) ∉ S.image singleton := by
      rintro empty
      obtain ⟨i,_,hi⟩ := mem_image.mp empty
      exact (singleton_nonempty i).ne_empty hi
    have lowset : insert ∅ (S.image singleton) ⊆ F.filter (fun b ↦ b.card≤1) := by
      intro b hb
      rcases mem_insert.mp hb with rfl | member
      · exact mem_filter.mpr ⟨down a ha ∅ (empty_subset _),by simp⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp member
        obtain ⟨s,hs,hi⟩ := mem_biUnion.mp hi
        exact mem_filter.mpr ⟨down s hs {i} (singleton_subset_iff.mpr hi),by simp [singleton]⟩
    have coordinates := (card_le_card lowset).trans low
    rw [card_insert_of_not_mem none,card_image_of_injective _ inject] at coordinates
    have size := member_lt F down d H B cap threshold
    exact (bounded_volume S F (B-1) supported (fun u hu ↦ by have := size u hu; omega)).trans
      ((volume_le _ _).trans (Nat.pow_le_pow_left coordinates _))
  · rw [not_nonempty_iff_eq_empty.mp populated,card_empty]
    exact Nat.zero_le _

/-- A binary index of this length suffices for the entire down-set. -/
theorem count_power (F : Finset (Finset I)) (down : ∀ a∈F, ∀ b⊆a, b∈F)
    (r d H B : ℕ) (low : (F.filter (fun a ↦ a.card≤1)).card ≤ r)
    (cap : (F.filter (fun a ↦ a.card=d)).card ≤ H) (threshold : H < B.choose d)
    (positive : 0<B) : F.card ≤ 2^((B-1)*Nat.clog 2 r) := by
  have powBound := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) r) (B-1)
  rw [←pow_mul,Nat.mul_comm (Nat.clog 2 r)] at powBound
  exact (count F down r d H B low cap threshold positive).trans powBound

/-- Without triples, the low layer of size r gives at most r² members,
including when the pair layer is unrestricted. -/
theorem no_triples (F : Finset (Finset I)) (down : ∀ a∈F, ∀ b⊆a, b∈F)
    (r : ℕ) (low : (F.filter (fun a ↦ a.card≤1)).card ≤ r)
    (cap : (F.filter (fun a ↦ a.card=3)).card ≤ 0) : F.card ≤ r^2 :=
  count F down r 3 0 3 low cap (by decide) (by decide)

end LogRank.HigherMomentCount
