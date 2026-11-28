import conjectures.SpanningTreeLeaves.LeafBound
import Mathlib.Data.Fintype.EquivFin

namespace Autoproofs.Sharpness
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A hub, k mutually adjacent neighbors, and p pendant neighbors. -/
def exampleGraph (c : V) (K : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x = c ∨ y = c ∨ x ∈ K ∧ y ∈ K)
  symm x y h := ⟨h.1.symm,by tauto⟩
  loopless _ h := h.1 rfl

def Universal (G : SimpleGraph V) (c : V) := ∀ x, x ≠ c → G.Adj x c

private theorem radial_identity (G : SimpleGraph V) (u : V) (hu : Universal G u) :
    2*(Leaves.layer G u 1).edgeFinset.card + 2*(Fintype.card V-1) = 2*G.edgeFinset.card := by
  classical
  let H := Leaves.layer G u 1
  have du {v : V} (hv : v ≠ u) : G.dist v u = 1 := dist_eq_one_iff_adj.mpr (hu _ hv)
  have setu : G.neighborFinset u = univ.erase u := by ext x; simp [G.mem_neighborFinset]; exact ⟨fun h => h.ne.symm,fun h => (hu _ h).symm⟩
  have noedge : H.degree u = 0 := Nat.eq_zero_of_not_pos (fun h => by
    obtain ⟨v,hv⟩ := (H.degree_pos_iff_exists_adj u).mp h
    have hd := hv.2.1
    rw [G.dist_self] at hd
    contradiction)
  have diff (v : V) (hv : v ≠ u) : H.degree v + 1 = G.degree v := by
    have he : H.neighborFinset v = (G.neighborFinset v).erase u := by
      ext x
      simp only [mem_neighborFinset,mem_erase]
      change G.Adj v x ∧ G.dist v u = 1 ∧ G.dist x u = 1 ↔ x ≠ u ∧ G.Adj v x
      constructor
      · rintro ⟨ha,_,hx⟩; exact ⟨(dist_eq_one_iff_adj.mp hx).ne,ha⟩
      · rintro ⟨hx,ha⟩; exact ⟨ha,du hv,du hx⟩
    have hmem := (G.mem_neighborFinset v u).mpr (hu v hv)
    have := card_erase_add_one hmem
    simpa only [← he,card_neighborFinset_eq_degree] using this
  have ds : G.degree u = Fintype.card V - 1 := by rw [← card_neighborFinset_eq_degree,setu,card_erase_of_mem (mem_univ _),card_univ]
  have heq := sum_congr (s₁ := univ.erase u) (s₂ := univ.erase u) rfl (fun v hv => diff v (mem_erase.mp hv).1)
  rw [sum_add_distrib] at heq
  have h1 := sum_erase_add (univ : Finset V) (fun v => H.degree v) (mem_univ u)
  have h2 := sum_erase_add (univ : Finset V) (fun v => G.degree v) (mem_univ u)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,card_erase_of_mem (mem_univ u),card_univ] at heq
  dsimp only at h1 h2
  rw [noedge,H.sum_degrees_eq_twice_card_edges] at h1
  rw [ds,G.sum_degrees_eq_twice_card_edges] at h2
  change 2*H.edgeFinset.card + 2*(Fintype.card V-1) = 2*G.edgeFinset.card
  omega

theorem example_counts (c : V) (K : Finset V) (hcK : c ∉ K) (hk : 2 ≤ K.card) :
    let G := exampleGraph c K
    G.Connected ∧
    (Leaves.leaves G).card = Fintype.card V - (K.card+1) ∧
    Leaves.MaximumValue (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)
      (fun T => (Leaves.leaves T).card) (Fintype.card V-1) ∧
    Leaves.MaximumValue (Leaves.Center G)
      (fun u => (Leaves.layer G u (Leaves.ecc G u)).edgeFinset.card) (K.card*(K.card-1)/2) := by
  classical
  let G := exampleGraph c K
  have hub : Universal G c := fun x h => ⟨h,Or.inr (Or.inl rfl)⟩
  have hn : 3 ≤ Fintype.card V := by
    have h := card_le_univ (insert c K)
    rw [card_insert_of_not_mem hcK] at h
    omega
  letI : Nonempty V := ⟨c⟩
  have conn : G.Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨c,fun v => ?_⟩
    by_cases h : v = c
    · subst v; exact Reachable.refl c
    · exact (hub _ h).symm.reachable
  have neigh (v : V) : G.neighborFinset v = if v = c then univ.erase c else
      if v ∈ K then insert c (K.erase v) else {c} := by
    ext y
    rw [mem_neighborFinset]
    change (v ≠ y ∧ (v = c ∨ y = c ∨ v ∈ K ∧ y ∈ K)) ↔ _
    split_ifs with h1 h2 <;> simp_all [ne_comm] <;> aesop
  have deg (v : V) : G.degree v = if v = c then Fintype.card V-1 else if v ∈ K then K.card else 1 := by
    rw [← card_neighborFinset_eq_degree,neigh]
    split_ifs with h1 h2
    · simp
    · have hnc : c ∉ K.erase v := fun h => hcK (mem_erase.mp h).2
      rw [card_insert_of_not_mem hnc,card_erase_add_one h2]
    · simp
  have lf : Leaves.leaves G = univ \ insert c K := by
    ext v
    simp only [Leaves.leaves,mem_filter,mem_univ,true_and,mem_sdiff,mem_insert,deg]
    split_ifs <;> simp_all <;> omega
  have hlf : (Leaves.leaves G).card = Fintype.card V - (K.card+1) := by
    rw [lf,card_sdiff (subset_univ _),card_univ,card_insert_of_not_mem hcK]
  have ecc1 : Leaves.ecc G c = 1 := by
    obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
    apply le_antisymm
    · apply Finset.sup_le; intro v _
      by_cases h : v=c
      · simp [h,G.dist_self]
      · exact (dist_eq_one_iff_adj.mpr (hub _ h)).le
    · have l := Finset.le_sup (f := fun v => G.dist v c) (mem_univ w)
      change G.dist w c ≤ Leaves.ecc G c at l
      rwa [dist_eq_one_iff_adj.mpr (hub _ hw)] at l
  have eccpos (u : V) : 1 ≤ Leaves.ecc G u := by
    obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
    exact Nat.le_trans ((conn w u).pos_dist_of_ne hw) (Finset.le_sup (f := fun v => G.dist v u) (mem_univ w))
  have center : Leaves.Center G c := fun v => ecc1 ▸ eccpos v
  let H := Leaves.layer G c 1
  have radialDegree (x : V) : H.degree x = if x ∈ K then K.card-1 else 0 := by
    have sn : H.neighborFinset x = if x ∈ K then K.erase x else ∅ := by
      ext y
      rw [mem_neighborFinset]
      change (G.Adj x y ∧ G.dist x c = 1 ∧ G.dist y c = 1) ↔ _
      have iff1 (z : V) : G.dist z c = 1 ↔ z ≠ c :=
        ⟨fun h => (dist_eq_one_iff_adj.mp h).ne,fun h => dist_eq_one_iff_adj.mpr (hub _ h)⟩
      rw [iff1,iff1]
      change ((x ≠ y ∧ (x=c ∨ y=c ∨ x∈K ∧ y∈K)) ∧ _ ∧ _) ↔ _
      split_ifs <;> simp_all [ne_comm] <;> aesop
    rw [← card_neighborFinset_eq_degree,sn]
    split_ifs with hx
    · exact card_erase_of_mem hx
    · rfl
  have edgeH : 2 * H.edgeFinset.card = K.card*(K.card-1) := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    simp [radialDegree,Finset.sum_ite_mem]
  have mval : Leaves.MaximumValue (Leaves.Center G)
      (fun u => (Leaves.layer G u (Leaves.ecc G u)).edgeFinset.card) (K.card*(K.card-1)/2) := by
    have mH : H.edgeFinset.card = K.card*(K.card-1)/2 := by omega
    refine ⟨⟨c,center,by change (Leaves.layer G c (Leaves.ecc G c)).edgeFinset.card = _; rw [ecc1]; exact mH⟩,?_⟩
    intro u hu
    have eu : Leaves.ecc G u = 1 := le_antisymm ((hu c).trans_eq ecc1) (eccpos _)
    have hu' : Universal G u := by
      intro v hv
      have l : G.dist v u ≤ Leaves.ecc G u := Finset.le_sup (f := fun v => G.dist v u) (mem_univ v)
      have pos := (conn v u).pos_dist_of_ne hv
      exact dist_eq_one_iff_adj.mp (by omega)
    have h1 := radial_identity G c hub
    have h2 := radial_identity G u hu'
    change (Leaves.layer G u (Leaves.ecc G u)).edgeFinset.card ≤ _
    rw [eu]
    change 2*H.edgeFinset.card + _ = _ at h1
    omega
  -- A spanning tree inside the hub star retains all its pendant edges.
  let S := exampleGraph c (∅ : Finset V)
  have sub : S ≤ G := by intro a b h; exact ⟨h.1,h.2.elim Or.inl (fun q => q.elim (fun h => Or.inr (Or.inl h)) (by simp))⟩
  have hSc : S.Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨c,fun v => ?_⟩
    by_cases hv : v=c
    · subst v; exact Reachable.refl c
    · exact (show S.Adj c v from ⟨Ne.symm hv,Or.inl rfl⟩).reachable
  obtain ⟨T,hTS,hT⟩ := hSc.exists_isTree_le
  have hL (F : SimpleGraph V) (ht : F.IsTree) : (Leaves.leaves F).card ≤ Fintype.card V - 1 := by
    apply Nat.le_of_not_gt
    intro hbad
    have all : Leaves.leaves F = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; exact Nat.le_of_pred_lt hbad)
    have de (v : V) : F.degree v = 1 := (mem_filter.mp (show v ∈ Leaves.leaves F from all ▸ mem_univ v)).2
    have ds : Fintype.card V = 2*F.edgeFinset.card := by
      calc
        Fintype.card V = ∑ _ : V, (1 : ℕ) := by simp
        _ = ∑ v : V, F.degree v := by simp only [de]
        _ = _ := F.sum_degrees_eq_twice_card_edges
    have te := ht.card_edgeFinset
    clear * - te ds hn
    omega
  have subLf : univ.erase c ⊆ Leaves.leaves T := by
    intro v hv
    have hnvc := (mem_erase.mp hv).1
    have us : T.neighborFinset v ⊆ {c} := by
      intro y hy
      have h := hTS ((T.mem_neighborFinset _ _).mp hy)
      rcases h.2 with h | h | h
      · exact (hnvc h).elim
      · exact mem_singleton.mpr h
      · exact (Finset.not_mem_empty _ h.1).elim
    have le := card_le_card us
    rw [card_singleton,card_neighborFinset_eq_degree] at le
    have pos : 0 < T.degree v := by
      obtain ⟨p⟩ := hT.1 v c
      cases p with
      | nil => exact (hnvc rfl).elim
      | cons a _ => exact (T.degree_pos_iff_exists_adj _).mpr ⟨_,a⟩
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have lower := card_le_card subLf
  rw [card_erase_of_mem (mem_univ _),card_univ] at lower
  exact ⟨conn,hlf,⟨⟨T,⟨hTS.trans sub,hT⟩,le_antisymm (hL T hT) lower⟩,fun F h => hL F h.2⟩,mval⟩

end
end Autoproofs.Sharpness
