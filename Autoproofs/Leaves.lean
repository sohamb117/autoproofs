import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Real.Sqrt

namespace Autoproofs.Leaves

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def leaves (G : SimpleGraph V) : Finset V := univ.filter (fun v => G.degree v = 1)

/-- Edges induced by the distance-r layer, keeping all other vertices as isolates. -/
def layer (G : SimpleGraph V) (c : V) (r : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ G.dist x c = r ∧ G.dist y c = r
  symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless _ h := G.loopless _ h.1

omit [Fintype V] in
private theorem closer {G : SimpleGraph V} (hc : G.Connected) (c x : V) (hx : x ≠ c) :
    ∃ y, G.Adj x y ∧ G.dist y c < G.dist x c := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x c
  cases p with
  | nil => exact (hx rfl).elim
  | cons ha tail =>
    exact ⟨_, ha, by
      have ht := G.dist_le tail
      rw [← hp, Walk.length_cons]
      omega⟩

omit [Fintype V] in
theorem parentMap {G : SimpleGraph V} (hc : G.Connected) (c : V) :
    ∃ p : V → V, ∀ x, x ≠ c → G.Adj x (p x) ∧ G.dist x c = G.dist (p x) c + 1 := by
  classical
  have chooseOne (x : V) : ∃ y, x ≠ c → G.Adj x y ∧ G.dist x c = G.dist y c + 1 := by
    by_cases hx : x = c
    · exact ⟨c, fun hh => (hh hx).elim⟩
    · obtain ⟨y, hxy, hl⟩ := closer hc c x hx
      have hu := hc.dist_triangle (u := x) (v := y) (w := c)
      rw [dist_eq_one_iff_adj.mpr hxy] at hu
      exact ⟨y, fun _ => ⟨hxy, by omega⟩⟩
  choose p hp using chooseOne
  exact ⟨p, hp⟩

private theorem pos_tree_degree {G T : SimpleGraph V} (hc : T.Connected) (x : V)
    (hy : ∃ y, G.Adj x y) : 0 < T.degree x := by
  obtain ⟨y, hxy⟩ := hy
  obtain ⟨p⟩ := hc x y
  cases p with
  | nil => exact (hxy.ne rfl).elim
  | cons h t => exact (T.degree_pos_iff_exists_adj x).mpr ⟨_, h⟩

/-- Integer certificate counting the distinct outer-layer endpoints as extra leaves. -/
theorem root_count (G : SimpleGraph V) (hc : G.Connected) (c : V) (r : ℕ)
    (hr : ∀ v, G.dist v c ≤ r) :
    ∃ (T : SimpleGraph V) (k : ℕ), T ≤ G ∧ T.IsTree ∧
      (leaves G).card + k ≤ (leaves T).card ∧
      2 * (layer G c r).edgeFinset.card ≤ k * (k-1) := by
  classical
  have choiceParent (x : V) : ∃ y, x ≠ c → G.Adj x y ∧ G.dist y c < G.dist x c := by
    by_cases hx : x = c
    · exact ⟨c, fun hn => (hn hx).elim⟩
    · obtain ⟨y, hy⟩ := closer hc c x hx
      exact ⟨y, fun _ => hy⟩
  choose p hp using choiceParent
  let parentEdge (x y : V) : Prop := x ≠ c ∧ p x = y
  let B : SimpleGraph V := {
    Adj := fun x y => parentEdge x y ∨ parentEdge y x
    symm := fun _ _ h => h.symm
    loopless := by
      intro x h
      have hh : parentEdge x x := h.elim id id
      exact (hp x hh.1).1.ne hh.2.symm }
  have move {x y : V} (h : parentEdge x y) :
      G.Adj x y ∧ G.dist y c < G.dist x c := h.2 ▸ hp x h.1
  have hBG : B ≤ G := by
    intro x y h
    exact h.elim (fun hx => (move hx).1) (fun hy => (move hy).1.symm)
  have hroot (x : V) : B.Reachable x c := by
    induction k : G.dist x c using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases hx : x = c
      · subst x; exact Reachable.refl _
      · have hstep : B.Adj x (p x) := Or.inl ⟨hx, rfl⟩
        exact hstep.reachable.trans (ih _ (k ▸ (hp x hx).2) _ rfl)
  letI : Nonempty V := ⟨c⟩
  have hBc : B.Connected := ⟨fun x y => (hroot x).trans (hroot y).symm⟩
  obtain ⟨T, hTB, hT⟩ := hBc.exists_isTree_le
  have hTG := hTB.trans hBG
  let H := layer G c r
  let A := univ.filter (fun v => 0 < H.degree v)
  have hA (x : V) : x ∈ A ↔ ∃ y, H.Adj x y := by
    simp [A, H.degree_pos_iff_exists_adj]
  have hOrig : leaves G ⊆ leaves T := by
    intro x hx
    have hxG : G.degree x = 1 := (mem_filter.mp hx).2
    have hle := T.degree_le_of_le (v := x) hTG
    have pos := pos_tree_degree hT.1 x
      ((G.degree_pos_iff_exists_adj x).mp (by omega))
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hExtra (x : V) (hx : x ∈ A) : x ∈ leaves T ∧ x ∉ leaves G := by
    obtain ⟨y, hxy⟩ := (hA x).mp hx
    obtain ⟨hadj, hxr, hyr⟩ := hxy
    have hxc : x ≠ c := by
      intro he
      subst x
      rw [G.dist_self] at hxr
      have hz : G.dist y c = 0 := by omega
      exact hadj.ne (((hc y c).dist_eq_zero_iff.mp hz).symm)
    have hpar := hp x hxc
    have hxyParent : p x ≠ y := by
      intro he
      rw [he, hyr, hxr] at hpar
      exact (Nat.lt_irrefl _) hpar.2
    have hbound : T.neighborFinset x ⊆ {p x} := by
      intro z hz
      have hzB := hTB ((T.mem_neighborFinset x z).mp hz)
      rcases hzB with h | h
      · exact mem_singleton.mpr h.2.symm
      · have hrz := hr z
        have hlt := (move h).2
        omega
    have hdegT := card_le_card hbound
    rw [card_singleton] at hdegT
    have hpos := pos_tree_degree hT.1 x ⟨y, hadj⟩
    have hg : ({p x, y} : Finset V) ⊆ G.neighborFinset x := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hpar.1
      · exact (G.mem_neighborFinset _ _).mpr hadj
    have hg2 := card_le_card hg
    rw [card_pair hxyParent] at hg2
    change 2 ≤ G.degree x at hg2
    change T.degree x ≤ 1 at hdegT
    exact ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, fun h => by
      have hx1 := (mem_filter.mp h).2
      change G.degree x = 1 at hx1
      omega⟩
  have hd : Disjoint (leaves G) A := disjoint_left.mpr fun x hx ha => (hExtra x ha).2 hx
  have hcard := card_le_card (union_subset hOrig (fun _ hx => (hExtra _ hx).1))
  rw [card_union_of_disjoint hd] at hcard
  have hdeg (x : V) : H.degree x ≤ if x ∈ A then A.card-1 else 0 := by
    split_ifs with hx
    · have sub : H.neighborFinset x ⊆ A.erase x := by
        intro y hy
        have ha := (H.mem_neighborFinset _ _).mp hy
        exact mem_erase.mpr ⟨ha.ne.symm,(hA _).mpr ⟨x,ha.symm⟩⟩
      simpa [card_erase_of_mem hx] using card_le_card sub
    · exact Nat.le_of_not_gt (fun hpos => hx (mem_filter.mpr ⟨mem_univ _, hpos⟩))
  have hs := Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ => hdeg x)
  rw [H.sum_degrees_eq_twice_card_edges] at hs
  exact ⟨T,A.card,hTG,hT,hcard,by simpa [Finset.sum_ite_mem] using hs⟩

theorem root_bound (G : SimpleGraph V) (hc : G.Connected) (c : V) (r : ℕ)
    (hr : ∀ v, G.dist v c ≤ r) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ((leaves G).card : ℝ) + Real.sqrt (2 * ((layer G c r).edgeFinset.card : ℝ))
        ≤ (leaves T).card := by
  obtain ⟨T,k,hTG,ht,hl,he⟩ := root_count G hc c r hr
  have hb := he.trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
  have hs : Real.sqrt (2 * ((layer G c r).edgeFinset.card : ℝ)) ≤ k :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by rw [pow_two]; exact_mod_cast hb⟩
  exact ⟨T,hTG,ht,(add_le_add_left hs _).trans (by exact_mod_cast hl)⟩

theorem root_strict (G : SimpleGraph V) (hc : G.Connected) (c : V) (r : ℕ)
    (hr : ∀ v, G.dist v c ≤ r) (hm : 0 < (layer G c r).edgeFinset.card) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ((leaves G).card : ℝ) + Real.sqrt (2 * ((layer G c r).edgeFinset.card : ℝ))
        < (leaves T).card := by
  obtain ⟨T,k,hTG,ht,hl,he⟩ := root_count G hc c r hr
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at he; omega)
  have hb := he.trans_lt (Nat.mul_lt_mul_of_pos_left (show k-1 < k by omega) hk)
  have hs : Real.sqrt (2 * ((layer G c r).edgeFinset.card : ℝ)) < k := by
    apply (Real.sqrt_lt' (by exact_mod_cast hk)).mpr
    rw [pow_two]; exact_mod_cast hb
  exact ⟨T,hTG,ht,(add_lt_add_left hs _).trans_le (by exact_mod_cast hl)⟩

def ecc (G : SimpleGraph V) (c : V) : ℕ := univ.sup fun v => G.dist v c
def Center (G : SimpleGraph V) (c : V) := ∀ x, ecc G c ≤ ecc G x
def MaximumValue {α : Type*} (p : α → Prop) (f : α → ℕ) (n : ℕ) :=
  (∃ x, p x ∧ f x = n) ∧ ∀ x, p x → f x ≤ n

theorem conjecture_157 (G : SimpleGraph V) (hc : G.Connected) (L m : ℕ)
    (hL : MaximumValue (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)
      (fun T => (leaves T).card) L)
    (hm : MaximumValue (Center G) (fun c => (layer G c (ecc G c)).edgeFinset.card) m) :
    ((leaves G).card : ℝ) + Real.sqrt (2 * (m : ℝ)) ≤ L := by
  obtain ⟨c, _, hm'⟩ := hm.1
  obtain ⟨T, hTG, ht, hb⟩ := root_bound G hc c (ecc G c)
    (fun v => Finset.le_sup (f := fun v => G.dist v c) (mem_univ v))
  rw [← hm']
  exact hb.trans (by exact_mod_cast hL.2 T ⟨hTG, ht⟩)

end
end Autoproofs.Leaves
