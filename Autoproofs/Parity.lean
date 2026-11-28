import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Autoproofs.Parity

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def evens (a : V) := univ.filter fun x => G.dist a x % 2 = 0
def transmission (b : V) := ∑ x, G.dist b x
def Total (D : Finset V) := ∀ v, ∃ w ∈ D, G.Adj v w
def MinimalTotal (D : Finset V) := Total G D ∧ ∀ E ⊆ D, Total G E → D ⊆ E
def WellTotal := ∀ D, MinimalTotal G D → ∀ E, Total G E → D.card ≤ E.card

/-- In fact a single pair of vertices witnessing this inequality suffices. -/
theorem pair_bound (hc : G.Connected) (hn : 1 < Fintype.card V) (a b : V)
    (hab : transmission G b ≤ (evens G a).card) : WellTotal G := by
  classical
  have dis : Disjoint (evens G a) (G.neighborFinset a) := by
    apply disjoint_left.mpr
    intro x he hx
    have hd := SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset a x).mp hx)
    have h := (mem_filter.mp he).2
    simp [hd] at h
  have bound := card_le_univ ((evens G a) ∪ G.neighborFinset a)
  rw [card_union_of_disjoint dis] at bound
  change (evens G a).card + G.degree a ≤ Fintype.card V at bound
  obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card hn a
  obtain ⟨p⟩ := hc a v
  have hadj : ∃ w, G.Adj a w := by
    cases p with
    | nil => exact (hv rfl).elim
    | cons h _ => exact ⟨_,h⟩
  have hpos := (G.degree_pos_iff_exists_adj a).mpr hadj
  let one (x : V) := if x = b then 0 else 1
  have base (x : V) : one x ≤ G.dist b x := by
    by_cases h : x = b
    · simp [one,h]
    · simpa [one,h] using (hc b x).pos_dist_of_ne (Ne.symm h)
  have cnt : ∑ x, one x = Fintype.card V - 1 := by
    have hf : univ.filter (fun x : V => ¬x = b) = univ.erase b := by ext; simp
    simp [one, Finset.sum_ite,hf]
  have lower := sum_le_sum (s := (univ : Finset V)) (fun x _ => base x)
  rw [cnt] at lower
  change Fintype.card V - 1 ≤ transmission G b at lower
  have hdeg : G.degree a = 1 := by omega
  have heq : ∑ x, one x = ∑ x, G.dist b x := by
    rw [cnt]; change _ = transmission G b; omega
  have universal {x : V} (hx : x ≠ b) : G.Adj b x := by
    apply SimpleGraph.dist_eq_one_iff_adj.mp
    by_contra hne
    have hge := base x
    have hstrict : one x < G.dist b x := by
      simp [one,hx] at hge ⊢
      omega
    have hh := Finset.sum_lt_sum (fun y (_ : y ∈ (univ : Finset V)) => base y)
      ⟨x, mem_univ _, hstrict⟩
    omega
  have uniqueNeighbor {x y : V} (hx : G.Adj a x) (hy : G.Adj a y) : x = y := by
    exact card_le_one.mp (show (G.neighborFinset a).card ≤ 1 from hdeg.le) x
      ((G.mem_neighborFinset _ _).mpr hx) y ((G.mem_neighborFinset _ _).mpr hy)
  have force {D : Finset V} (hD : Total G D) : b ∈ D := by
    obtain ⟨w, hw, haw⟩ := hD a
    by_cases he : a = b
    · subst b
      obtain ⟨t, ht, hwt⟩ := hD w
      by_contra hn'
      have ht' : t ≠ a := fun eq => hn' (eq ▸ ht)
      have htw := uniqueNeighbor (universal ht') haw
      exact hwt.ne htw.symm
    · exact uniqueNeighbor haw (universal he).symm ▸ hw
  intro D hm E hE
  obtain ⟨w, hw, hbw⟩ := hm.1 b
  have hp : Total G {b,w} := by
    intro v
    by_cases h : v = b
    · subst v; exact ⟨w, by simp, hbw⟩
    · exact ⟨b, by simp, (universal h).symm⟩
  have sub : ({b,w} : Finset V) ⊆ D := by
    intro u hu
    rcases mem_insert.mp hu with h | h
    · exact h ▸ force hm.1
    · exact (mem_singleton.mp h) ▸ hw
  have eq := Finset.Subset.antisymm (hm.2 _ sub hp) sub
  obtain ⟨u, hu, hbu⟩ := hE b
  have subE : ({b,u} : Finset V) ⊆ E := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact h ▸ force hE
    · exact (mem_singleton.mp h) ▸ hu
  have lb := card_le_card subE
  rw [card_pair hbu.ne] at lb
  rwa [eq,card_pair hbw.ne]

theorem conjecture_320 (hc : G.Connected) (hn : 1 < Fintype.card V) (a b : V)
    (_hmax : ∀ x, (evens G x).card ≤ (evens G a).card)
    (_hmin : ∀ x, transmission G b ≤ transmission G x)
    (h : (evens G a).card = transmission G b) : WellTotal G :=
  pair_bound G hc hn a b h.ge

end
end Autoproofs.Parity
