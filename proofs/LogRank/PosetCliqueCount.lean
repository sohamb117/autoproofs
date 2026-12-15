import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! A finite downward-closed family is controlled by the number of its
two-element members. Peeling low-degree vertices charges each nonisolated
step to an edge that disappears. -/

namespace LogRank.PosetCliqueCount

open Finset

variable {I : Type*} [DecidableEq I]

def edges (F : Finset (Finset I)) : Finset (Finset I) := F.filter (fun a ↦ a.card = 2)

private def neighbors (S : Finset I) (E : Finset (Finset I)) (v : I) : Finset I :=
  (S.erase v).filter (fun u ↦ {u,v} ∈ E)

private theorem degree_le_incidence (S : Finset I) (E : Finset (Finset I)) (v : I) :
    (neighbors S E v).card ≤ (E.filter (fun a ↦ v ∈ a)).card := by
  apply card_le_card_of_injOn (fun u ↦ ({u,v} : Finset I))
  · intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).2,by simp⟩
  · intro u hu w _ eqn
    change ({u,v} : Finset I) = {w,v} at eqn
    have mem : u ∈ ({w,v} : Finset I) := by rw [←eqn]; exact mem_insert_self u {v}
    rcases mem_insert.mp mem with eqn | eqn
    · exact eqn
    · exact ((mem_erase.mp (mem_filter.mp hu).1).1 (mem_singleton.mp eqn)).elim

private theorem sparse_vertex (S : Finset I) (E : Finset (Finset I)) (k : ℕ)
    (shape : ∀ e ∈ E, e.card = 2) (nonempty : S.Nonempty)
    (small : 2*E.card < (k+1)*(k+2)) : ∃ v∈S, (neighbors S E v).card ≤ k := by
  by_contra! dense
  obtain ⟨v,hv⟩ := nonempty
  have cap := card_le_card (filter_subset (fun u ↦ ({u,v} : Finset I) ∈ E) (S.erase v))
  change (neighbors S E v).card ≤ (S.erase v).card at cap
  rw [card_erase_of_mem hv] at cap
  have pop : k+2 ≤ S.card := by have := dense v hv; omega
  have count : S.card • (k+1) ≤ E.card • (2 : ℕ) :=
    card_nsmul_le_card_nsmul (fun (u : I) (a : Finset I) ↦ u∈a)
      (fun u hu ↦ (dense u hu).trans_le (degree_le_incidence S E u))
      (fun a ha ↦ (card_le_card (show (S.bipartiteBelow (fun u (e : Finset I) ↦ u∈e) a) ⊆ a from
        fun _ h ↦ (mem_filter.mp h).2)).trans (shape a ha).le)
  change S.card*(k+1) ≤ E.card*2 at count
  have scale := Nat.mul_le_mul_right (k+1) pop
  nlinarith

private theorem containing_bound (S : Finset I) (F : Finset (Finset I))
    (supported : ∀ a∈F, a ⊆ S) (down : ∀ a∈F, ∀ b⊆a, b∈F) (v : I) :
    (F.filter (fun a ↦ v∈a)).card ≤ 2^(neighbors S (edges F) v).card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun a ↦ a.erase v)
  · intro a ha
    obtain ⟨ha,hv⟩ := mem_filter.mp ha
    apply mem_powerset.mpr
    intro w hw
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨ne,supported a ha hw⟩,mem_filter.mpr ⟨?_,?_⟩⟩
    · apply down a ha
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hw
      · exact mem_singleton.mp hz ▸ hv
    · simp [ne]
  · intro a ha b hb equal
    calc
      a = insert v (a.erase v) := (insert_erase (mem_filter.mp ha).2).symm
      _ = insert v (b.erase v) := congrArg (insert v) equal
      _ = b := insert_erase (mem_filter.mp hb).2

/-- A down-set supported on n coordinates with m two-element members has
at most 1+n+m·2ᵏ members when 2m<(k+1)(k+2). -/
theorem count (S : Finset I) (F : Finset (Finset I))
    (supported : ∀ a∈F, a⊆S) (down : ∀ a∈F, ∀ b⊆a, b∈F)
    (k : ℕ) (threshold : 2*(edges F).card < (k+1)*(k+2)) :
    F.card ≤ 1+S.card+(edges F).card*2^k := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    by_cases nonempty : S.Nonempty
    · obtain ⟨v,hv,degree⟩ := sparse_vertex S (edges F) k (fun _ he ↦ (mem_filter.mp he).2) nonempty threshold
      let G := F.filter (fun a ↦ v∉a)
      have inc : edges G ⊆ edges F := by
        intro a ha
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
      have using_G := ih (S.erase v) (erase_ssubset hv) G
        (fun a ha u hu ↦ mem_erase.mpr ⟨fun e ↦ (mem_filter.mp ha).2 (e ▸ hu), supported a (mem_filter.mp ha).1 hu⟩)
        (fun a ha b sub ↦ mem_filter.mpr ⟨down a (mem_filter.mp ha).1 b sub,fun h ↦ (mem_filter.mp ha).2 (sub h)⟩)
        (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_le_card inc)) threshold)
      rw [card_erase_of_mem hv] at using_G
      let N := neighbors S (edges F) v
      have layers := filter_card_add_filter_neg_card_eq_card (s:=F) (fun a ↦ v∈a)
      change (F.filter (fun a ↦ v∈a)).card + G.card = F.card at layers
      have with_v := containing_bound S F supported down v
      change (F.filter (fun a ↦ v∈a)).card ≤ 2^N.card at with_v
      by_cases live : N.Nonempty
      · obtain ⟨u,hu⟩ := live
        have edgemem : ({u,v} : Finset I) ∈ edges F := (mem_filter.mp hu).2
        have missing : ({u,v} : Finset I) ∉ edges G := by
          intro inG
          exact (mem_filter.mp (mem_filter.mp inG).1).2 (by simp)
        have lost : (edges G).card + 1 ≤ (edges F).card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eqn ↦ missing (eqn ▸ edgemem)⟩)
        have budget := Nat.mul_le_mul_right (2^k) lost
        rw [Nat.add_mul,one_mul] at budget
        have fiber := with_v.trans (Nat.pow_le_pow_right (by decide) degree)
        omega
      · have emptyN := not_nonempty_iff_eq_empty.mp live
        rw [emptyN,card_empty,pow_zero] at with_v
        have budget := Nat.mul_le_mul_right (2^k) (card_le_card inc)
        have pos := card_pos.mpr nonempty
        omega
    · have emptyS := not_nonempty_iff_eq_empty.mp nonempty
      have comp : F ⊆ S.powerset := fun a ha ↦ mem_powerset.mpr (supported a ha)
      have cap := card_le_card comp
      rw [card_powerset,emptyS,card_empty,pow_zero] at cap
      omega

theorem count_sqrt (S : Finset I) (F : Finset (Finset I))
    (supported : ∀ a∈F, a⊆S) (down : ∀ a∈F, ∀ b⊆a, b∈F) :
    F.card ≤ 1+S.card+(edges F).card*2^(Nat.sqrt (2*(edges F).card)) := by
  apply count S F supported down
  have h := Nat.lt_succ_sqrt (2*(edges F).card)
  exact h.trans_le (Nat.mul_le_mul_left _ (by omega))

/-- A budget H on the number of pairs gives a binary index for the
members of a down-set within 2⌈log₂(n+1)⌉+⌊√(2H)⌋ bits. -/
theorem count_power (S : Finset I) (F : Finset (Finset I))
    (supported : ∀ a∈F, a⊆S) (down : ∀ a∈F, ∀ b⊆a, b∈F)
    (H : ℕ) (cap : (edges F).card ≤ H) :
    F.card ≤ 2^(2*Nat.clog 2 (S.card+1) + Nat.sqrt (2*H)) := by
  let k := Nat.sqrt (2*H)
  let l := Nat.clog 2 (S.card+1)
  have sub : edges F ⊆ S.powersetCard 2 := by
    intro a ha
    obtain ⟨inF,sz⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨supported a inF,sz⟩
  have mlen : (edges F).card ≤ S.card^2 :=
    (card_le_card sub).trans ((card_powersetCard 2 S).le.trans (Nat.choose_le_pow _ _))
  have term : 1+S.card+(edges F).card ≤ (S.card+1)^2 := by nlinarith
  have scale : 1+S.card ≤ (1+S.card)*2^k := Nat.le_mul_of_pos_right _ (by positivity)
  have log_cover : S.card+1 ≤ 2^l := Nat.le_pow_clog (by decide) _
  have exp_cover : Nat.sqrt (2*(edges F).card) ≤ k := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 cap)
  calc
    F.card ≤ 1+S.card+(edges F).card*2^(Nat.sqrt (2*(edges F).card)) := count_sqrt S F supported down
    _ ≤ (1+S.card+(edges F).card)*2^k := by
      rw [add_mul]
      exact Nat.add_le_add scale (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exp_cover))
    _ ≤ (2^l)^2*2^k := Nat.mul_le_mul_right _ (term.trans (Nat.pow_le_pow_left log_cover 2))
    _ = _ := by rw [← pow_mul, Nat.mul_comm l 2, ← pow_add]

/-- The ambient coordinate set can be arbitrarily large. In a down-set,
every coordinate that actually occurs contributes its singleton member. -/
theorem count_profile (F : Finset (Finset I)) (down : ∀ a∈F, ∀ b⊆a, b∈F)
    (r H : ℕ) (low : (F.filter (fun a ↦ a.card ≤ 1)).card ≤ r) (cap : (edges F).card ≤ H) :
    F.card ≤ 2^(2*Nat.clog 2 (r+1) + Nat.sqrt (2*H)) := by
  let S := F.biUnion id
  have supported : ∀ a∈F, a⊆S := fun a ha i hi ↦ mem_biUnion.mpr ⟨a,ha,hi⟩
  have used : S.card ≤ (F.filter (fun a ↦ a.card ≤ 1)).card := by
    apply card_le_card_of_injOn (fun i ↦ ({i} : Finset I))
    · intro i hi
      obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
      exact mem_filter.mpr ⟨down a ha {i} (singleton_subset_iff.mpr hi),by simp⟩
    · intro i _ j _ eqn
      simpa only [singleton_inj] using eqn
  apply (count_power S F supported down H cap).trans
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.clog_mono_right 2 (Nat.add_le_add_right (used.trans low) 1))) _

end LogRank.PosetCliqueCount
