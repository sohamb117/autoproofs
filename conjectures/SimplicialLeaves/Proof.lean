import conjectures.SpanningTreeLeaves.Proof
import Mathlib.Data.Fintype.EquivFin

namespace Autoproofs.Simplicial

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def IsCliqueNeighborhood (x : V) :=
  ∀ y z, G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z

def LocalCandidate (x : V) (S : Finset V) :=
  S ⊆ G.neighborFinset x ∧ ∀ y ∈ S, ∀ z ∈ S, ¬G.Adj y z

/-- In a graph with a pendant, one spanning tree has every simplicial vertex as a leaf. -/
theorem simultaneous (hc : G.Connected) (c : V) (hdeg : G.degree c = 1) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ x, IsCliqueNeighborhood G x → x ∈ Leaves.leaves T := by
  classical
  obtain ⟨p,hp⟩ := Leaves.parentMap hc c
  let F (x y : V) := x ≠ c ∧ p x = y
  let B : SimpleGraph V := {
    Adj := fun x y => F x y ∨ F y x
    symm := fun _ _ h => h.symm
    loopless := fun x h => by
      have hh : F x x := h.elim id id
      exact (hp _ hh.1).1.ne hh.2.symm }
  have edge {x y : V} (hf : F x y) : G.Adj x y ∧ G.dist x c = G.dist y c + 1 :=
    hf.2 ▸ hp _ hf.1
  have hBG : B ≤ G := fun _ _ h => h.elim (fun f => (edge f).1) (fun f => (edge f).1.symm)
  have reach (x : V) : B.Reachable x c := by
    induction k : G.dist x c using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases hx : x = c
      · subst x; exact Reachable.refl _
      · have hz := (hp x hx).2
        have hstep : B.Adj x (p x) := Or.inl ⟨hx,rfl⟩
        exact hstep.reachable.trans (ih _ (by omega) _ rfl)
  letI : Nonempty V := ⟨c⟩
  have hBc : B.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  obtain ⟨T,hTB,hT⟩ := hBc.exists_isTree_le
  have hTG := hTB.trans hBG
  refine ⟨T,hTG,hT,?_⟩
  intro x simx
  have pos : 0 < T.degree x := by
    have ng : ∃ w, G.Adj x w := by
      by_cases hx : x = c
      · subst x; exact (G.degree_pos_iff_exists_adj c).mp (by omega)
      · exact ⟨p x,(hp x hx).1⟩
    obtain ⟨w,hw⟩ := ng
    obtain ⟨q⟩ := hT.1 x w
    cases q with
    | nil => exact (hw.ne rfl).elim
    | cons a _ => exact (T.degree_pos_iff_exists_adj x).mpr ⟨_,a⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _, le_antisymm ?_ pos⟩
  by_cases hx : x = c
  · subst x; exact (T.degree_le_of_le (v := c) hTG).trans hdeg.le
  · have hsub : T.neighborFinset x ⊆ {p x} := by
      intro y hy
      rcases hTB ((T.mem_neighborFinset _ _).mp hy) with h | h
      · exact mem_singleton.mpr h.2.symm
      · have hY := edge h
        have hX := hp x hx
        have hne : y ≠ p x := by intro he; rw [he] at hY; omega
        have hShort := hc.dist_triangle (u := y) (v := p x) (w := c)
        rw [dist_eq_one_iff_adj.mpr (simx y (p x) hY.1.symm hX.1 hne)] at hShort
        omega
    simpa using card_le_card hsub

theorem conjecture_162 (hc : G.Connected) (hn : 1 < Fintype.card V)
    (a : V) (_hmin : ∀ x, G.degree a ≤ G.degree x)
    (loc : V → ℕ) (hloc : ∀ x, Leaves.MaximumValue (LocalCandidate G x) Finset.card (loc x))
    (b : V) (hb : ∀ x, loc b ≤ loc x) (L : ℕ)
    (hL : Leaves.MaximumValue (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)
      (fun T => (Leaves.leaves T).card) L) :
    (univ.filter (fun x => loc x = loc b)).card * (1 / G.degree a) ≤ L := by
  classical
  by_cases ha : G.degree a = 1
  · simp only [ha,Nat.div_one,Nat.mul_one]
    obtain ⟨T,hTG,hT,hleaf⟩ := simultaneous G hc a ha
    obtain ⟨S,hs,hsz⟩ := (hloc a).1
    have up := card_le_card hs.1
    change S.card ≤ G.degree a at up
    have small := hb a
    have hsub : univ.filter (fun x => loc x = loc b) ⊆ Leaves.leaves T := by
      intro x hx
      apply hleaf
      intro y z hxy hxz hne
      by_contra hyz
      have cand : LocalCandidate G x {y,z} := by
        constructor
        · intro w hw
          rcases mem_insert.mp hw with he | he
          · exact he ▸ (G.mem_neighborFinset _ _).mpr hxy
          · exact (mem_singleton.mp he) ▸ (G.mem_neighborFinset _ _).mpr hxz
        · intro u hu v hv huv
          simp only [mem_insert,mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact G.loopless _ huv
          · exact hyz huv
          · exact hyz huv.symm
          · exact G.loopless _ huv
      have hl := (hloc x).2 _ cand
      rw [card_pair hne] at hl
      have hex := (mem_filter.mp hx).2
      change loc x = loc b at hex
      omega
    exact (card_le_card hsub).trans (hL.2 T ⟨hTG,hT⟩)
  · have hpos : 0 < G.degree a := by
      obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card hn a
      obtain ⟨q⟩ := hc a w
      cases q with
      | nil => exact (hw rfl).elim
      | cons h _ => exact (G.degree_pos_iff_exists_adj a).mpr ⟨_,h⟩
    simp [Nat.div_eq_of_lt (show 1 < G.degree a by omega)]

end
end Autoproofs.Simplicial
