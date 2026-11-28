import conjectures.SimplicialLeaves.Proof

namespace Autoproofs.ComplementLeaves

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- The breadth-first parent tree retains every edge incident to its root. -/
theorem root_degree_tree (G : SimpleGraph V) (hc : G.Connected) (c : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ G.degree c ≤ T.degree c := by
  classical
  obtain ⟨p,hp⟩ := Leaves.parentMap hc c
  let F (x y : V) := x ≠ c ∧ p x = y
  let B : SimpleGraph V := {
    Adj := fun x y => F x y ∨ F y x
    symm := fun _ _ h => h.symm
    loopless := fun x h => by
      have hh : F x x := h.elim id id
      exact (hp _ hh.1).1.ne hh.2.symm }
  letI : DecidableRel B.Adj := fun _ _ => Classical.propDecidable _
  have edge {x y : V} (hf : F x y) : G.Adj x y := hf.2 ▸ (hp _ hf.1).1
  have hBG : B ≤ G := fun _ _ h => h.elim edge (fun f => (edge f).symm)
  have reach (x : V) : B.Reachable x c := by
    induction k : G.dist x c using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases hx : x = c
      · subst x; exact Reachable.refl _
      · have hh := (hp x hx).2
        have hb : B.Adj x (p x) := Or.inl ⟨hx,rfl⟩
        exact hb.reachable.trans (ih _ (by omega) _ rfl)
  letI : Nonempty V := ⟨c⟩
  have conn : B.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  have sub : B.edgeFinset ⊆ (univ.erase c).image (fun x => s(x,p x)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h : B.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rcases h with h | h
      · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨h.1,mem_univ _⟩,by rw [h.2]⟩
      · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨h.1,mem_univ _⟩,by rw [h.2,Sym2.eq_swap]⟩
  have upper := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _),card_univ] at upper
  have lower := conn.card_vert_le_card_edgeSet_add_one
  have order := Fintype.card_pos (α := V)
  have tree : B.IsTree := by
    apply isTree_iff_connected_and_card.mpr
    refine ⟨conn,?_⟩
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card] at lower ⊢
    omega
  refine ⟨B,hBG,tree,card_le_card ?_⟩
  intro x hx
  have hxG := (G.mem_neighborFinset _ _).mp hx
  have hd := dist_eq_one_iff_adj.mpr hxG.symm
  have hpar := (hp x hxG.ne.symm).2
  exact (B.mem_neighborFinset _ _).mpr (Or.inr
    ⟨hxG.ne.symm,(hc (p x) c).dist_eq_zero_iff.mp (by omega)⟩)

/-- Branching of degree d in a nontrivial tree guarantees at least d leaves. -/
theorem tree_degree_le_leaves (T : SimpleGraph V) (ht : T.IsTree) (c : V) :
    T.degree c ≤ (Leaves.leaves T).card := by
  classical
  have one (v : V) (hv : v ∈ univ.erase c) :
      2 ≤ T.degree v + (if v ∈ Leaves.leaves T then 1 else 0) := by
    have ne := (mem_erase.mp hv).1
    have pos : 0 < T.degree v := by
      obtain ⟨w⟩ := ht.1 v c
      cases w with
      | nil => exact (ne rfl).elim
      | cons a _ => exact (T.degree_pos_iff_exists_adj _).mpr ⟨_,a⟩
    simp only [Leaves.leaves,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have hs := sum_le_sum one
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at hs
  change (Fintype.card V - 1) * 2 ≤ (∑ v ∈ univ.erase c, T.degree v) +
    (∑ v ∈ univ.erase c, if v ∈ Leaves.leaves T then 1 else 0) at hs
  have leafsum : (∑ v ∈ univ.erase c, if v ∈ Leaves.leaves T then 1 else 0)
      ≤ (Leaves.leaves T).card := by
    rw [← sum_filter]
    simpa using card_le_card (show (univ.erase c).filter (· ∈ Leaves.leaves T) ⊆ Leaves.leaves T
      from fun _ hv => (mem_filter.mp hv).2)
  have hsum := sum_erase_add (univ : Finset V) (fun x => T.degree x) (mem_univ c)
  change (∑ x ∈ univ.erase c, T.degree x) + T.degree c = ∑ x, T.degree x at hsum
  rw [T.sum_degrees_eq_twice_card_edges] at hsum
  have he := ht.card_edgeFinset
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
  omega

/-- Pointwise form of #161. The independent set is in a neighborhood of the complement. -/
theorem local_bound (G : SimpleGraph V) (hc : G.Connected) (v : V) (K : Finset V)
    (hk : Simplicial.LocalCandidate Gᶜ v K) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ K.card ≤ (Leaves.leaves T).card := by
  classical
  letI : DecidableRel Gᶜ.Adj := fun _ _ => Classical.propDecidable _
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hv : v ∉ K := fun h => Gᶜ.loopless v ((Gᶜ.mem_neighborFinset _ _).mp (hk.1 h))
    obtain ⟨walk⟩ := hc x v
    obtain ⟨d,_,hd,hw⟩ := walk.exists_boundary_dart (K : Set V) hx hv
    have sub : insert d.snd (K.erase d.fst) ⊆ G.neighborFinset d.fst := by
      intro y hy
      apply (G.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hy with he | hy
      · exact he ▸ d.adj
      · obtain ⟨hne,hyK⟩ := mem_erase.mp hy
        exact Classical.byContradiction (fun h => hk.2 d.fst hd y hyK ⟨hne.symm,h⟩)
    have hsize := card_le_card sub
    rw [card_insert_of_not_mem (fun h => hw (mem_of_mem_erase h)),
      card_erase_add_one hd,card_neighborFinset_eq_degree] at hsize
    obtain ⟨T,hTG,ht,hr⟩ := root_degree_tree G hc d.fst
    exact ⟨T,hTG,ht,hsize.trans (hr.trans (tree_degree_le_leaves T ht _))⟩
  · obtain ⟨T,hTG,ht⟩ := hc.exists_isTree_le
    exact ⟨T,hTG,ht,by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩

theorem conjecture_161 (G : SimpleGraph V) (hc : G.Connected)
    (loc : V → ℕ) (hloc : ∀ v, Leaves.MaximumValue (Simplicial.LocalCandidate Gᶜ v)
      Finset.card (loc v)) (L : ℕ)
    (hL : Leaves.MaximumValue (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)
      (fun T => (Leaves.leaves T).card) L) :
    univ.sup loc ≤ L := by
  apply Finset.sup_le
  intro v _
  obtain ⟨K,hk,he⟩ := (hloc v).1
  obtain ⟨T,hTG,ht,hl⟩ := local_bound G hc v K hk
  exact he ▸ hl.trans (hL.2 T ⟨hTG,ht⟩)

end
end Autoproofs.ComplementLeaves
