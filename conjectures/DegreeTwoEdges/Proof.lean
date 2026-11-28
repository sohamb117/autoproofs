import conjectures.EvenDistanceDomination.Proof
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset

namespace Autoproofs.DegreeTwo

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def edgeSet (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun e => ∃ x y, G.Adj x y ∧ e = {x,y}
def inside (G : SimpleGraph V) :=
  (edgeSet G).filter fun e => ∀ x ∈ e, G.degree x = 2

def Packing (A F : Finset (Finset V)) :=
  F ⊆ A ∧ ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f

private def hits (A : Finset (Finset V)) (e : Finset V) :=
  A.filter fun f => ¬Disjoint e f

private theorem budget {A E : Finset (Finset V)} (hAE : A ⊆ E)
    (m : ℕ) (hm : ∀ F, Packing E F → F.card ≤ m)
    (cap : ∀ e ∈ A, (hits A e).card ≤ 3) (hbig : 3*m ≤ A.card)
    (seed : Finset (Finset V)) (hseed : Packing A seed)
    (hnon : ∀ f ∈ A, f.Nonempty) :
    3*seed.card ≤ (seed.biUnion (hits A)).card := by
  classical
  obtain ⟨F,hSF,hmax⟩ := Finite.exists_le_maximal (p := Packing A) hseed
  have hf := hmax.1
  have covers : A ⊆ F.biUnion (hits A) := by
    intro e he
    by_contra hn
    have hd (f : Finset V) (h : f ∈ F) : Disjoint f e := by
      exact Classical.byContradiction fun hh => hn (mem_biUnion.mpr ⟨f,h,mem_filter.mpr ⟨he,hh⟩⟩)
    have hIns : Packing A (insert e F) := by
      refine ⟨insert_subset he hf.1,?_⟩
      intro u hu v hv hne
      rcases mem_insert.mp hu with heu | hu
      · subst u
        have hvF := (mem_insert.mp hv).resolve_left hne.symm
        exact (hd v hvF).symm
      · rcases mem_insert.mp hv with hev | hv
        · subst v; exact hd u hu
        · exact hf.2 u hu v hv hne
    have heF := hmax.2 hIns (subset_insert _ _) (mem_insert_self _ _)
    have hdself := hd e heF
    obtain ⟨x,hx⟩ := hnon e he
    exact disjoint_left.mp hdself hx hx
  have split : F.biUnion (hits A) ⊆ seed.biUnion (hits A) ∪ (F \ seed).biUnion (hits A) := by
    intro e he
    obtain ⟨f,hf',hh⟩ := mem_biUnion.mp he
    by_cases hfs : f ∈ seed
    · exact mem_union_left _ (mem_biUnion.mpr ⟨f,hfs,hh⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨f,mem_sdiff.mpr ⟨hf',hfs⟩,hh⟩)
  have hu := (card_le_card (covers.trans split)).trans (card_union_le _ _)
  have hr := card_biUnion_le_card_mul (F \ seed) (hits A) 3
    (fun e he => cap _ (hf.1 ((mem_sdiff.mp he).1)))
  rw [card_sdiff hSF] at hr
  have hm' := hm F ⟨hf.1.trans hAE,hf.2⟩
  have hsz := card_le_card hSF
  omega

private theorem other (G : SimpleGraph V) {x y : V} (hd : G.degree x = 2) (ha : G.Adj x y) :
    ∃ z, z ≠ y ∧ G.Adj x z ∧ G.neighborFinset x = {y,z} := by
  classical
  have hy := (G.mem_neighborFinset _ _).mpr ha
  have hh : ((G.neighborFinset x).erase y).card = 1 := by
    rw [card_erase_of_mem hy]; change G.degree x - 1 = 1; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hh
  have hm : z ∈ (G.neighborFinset x).erase y := hz ▸ mem_singleton_self _
  have he := insert_erase hy
  rw [hz] at he
  exact ⟨z,(mem_erase.mp hm).1,(G.mem_neighborFinset _ _).mp (mem_erase.mp hm).2,he.symm⟩

private theorem containsEnd {G : SimpleGraph V} {f : Finset V} (hf : f ∈ edgeSet G)
    {x : V} (hx : x ∈ f) : ∃ t, G.Adj x t ∧ f = {x,t} := by
  classical
  obtain ⟨u,v,huv,rfl⟩ := (mem_filter.mp hf).2
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨v,huv,rfl⟩
  · exact ⟨u,huv.symm,Finset.pair_comm _ _⟩

private theorem localCover (G : SimpleGraph V) {x y z w : V}
    (hx : G.neighborFinset x = {y,z}) (hy : G.neighborFinset y = {x,w}) :
    hits (inside G) {x,y} ⊆ {{x,y},{x,z},{y,w}} := by
  classical
  intro f hf
  obtain ⟨hin,hinter⟩ := mem_filter.mp hf
  obtain ⟨v,hv,hvf⟩ := Finset.not_disjoint_iff.mp hinter
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · obtain ⟨t,ht,rfl⟩ := containsEnd (mem_filter.mp hin).1 hvf
    have hm := (G.mem_neighborFinset _ _).mpr ht
    rw [hx] at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp
  · obtain ⟨t,ht,rfl⟩ := containsEnd (mem_filter.mp hin).1 hvf
    have hm := (G.mem_neighborFinset _ _).mpr ht
    rw [hy] at hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp [Finset.pair_comm]

theorem triangle_forced (G : SimpleGraph V) (hc : G.Connected) (hn : 1 < Fintype.card V)
    (m : ℕ) (hmax : (∃ F, Packing (edgeSet G) F ∧ F.card = m) ∧
      ∀ F, Packing (edgeSet G) F → F.card ≤ m)
    (hh : 3*m ≤ (inside G).card) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (∀ v : V, v = x ∨ v = y ∨ v = z) ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  classical
  have cap (e : Finset V) (he : e ∈ inside G) : (hits (inside G) e).card ≤ 3 := by
    obtain ⟨hef,hd⟩ := mem_filter.mp he
    obtain ⟨x,y,hxy,rfl⟩ := (mem_filter.mp hef).2
    obtain ⟨z,_,_,hz⟩ := other G (hd x (by simp)) hxy
    obtain ⟨w,_,_,hw⟩ := other G (hd y (by simp)) hxy.symm
    exact (card_le_card (localCover G hz hw)).trans Finset.card_le_three
  have hnon (f : Finset V) (hf : f ∈ inside G) : f.Nonempty := by
    obtain ⟨x,y,_,rfl⟩ := (mem_filter.mp (mem_filter.mp hf).1).2
    exact ⟨x,by simp⟩
  have pack := budget (A := inside G) (E := edgeSet G) (filter_subset _ _) m hmax.2 cap hh
  have seedOne (e : Finset V) (he : e ∈ inside G) : 3 ≤ (hits (inside G) e).card := by
    have hp : Packing (inside G) {e} := by simp [Packing,he]
    simpa using pack {e} hp hnon
  have ha : (inside G).Nonempty := by
    obtain ⟨c⟩ := hc.nonempty
    obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card hn c
    obtain ⟨p⟩ := hc c v
    cases p with
    | nil => exact (hv rfl).elim
    | @cons _ y _ h _ =>
      have he : ({c,y} : Finset V) ∈ edgeSet G := mem_filter.mpr ⟨mem_univ _,c,y,h,rfl⟩
      have hpos := hmax.2 {{c,y}} (by simp [Packing,he])
      simp only [card_singleton] at hpos
      exact card_pos.mp (by omega)
  obtain ⟨e,he⟩ := ha
  obtain ⟨heg,hd⟩ := mem_filter.mp he
  obtain ⟨x,y,hxy,rfl⟩ := (mem_filter.mp heg).2
  obtain ⟨z,hzy,hxz,hNx⟩ := other G (hd x (by simp)) hxy
  obtain ⟨w,hwx,hyw,hNy⟩ := other G (hd y (by simp)) hxy.symm
  have eq := eq_of_subset_of_card_le (localCover G hNx hNy) (Finset.card_le_three.trans (seedOne _ he))
  have xz : ({x,z} : Finset V) ∈ inside G := by
    have h : ({x,z} : Finset V) ∈ hits (inside G) {x,y} := eq ▸ by simp
    exact (mem_filter.mp h).1
  have yw : ({y,w} : Finset V) ∈ inside G := by
    have h : ({y,w} : Finset V) ∈ hits (inside G) {x,y} := eq ▸ by simp
    exact (mem_filter.mp h).1
  have zw : z = w := by
    by_contra hzw
    let u : Finset V := {x,z}
    let v : Finset V := {y,w}
    have dis : Disjoint u v := by simp [u,v,hxy.ne.symm,hwx,hzy.symm,Ne.symm hzw]
    have ne : u ≠ v := by
      intro hv
      have hhx : x ∈ u := by simp [u]
      exact disjoint_left.mp dis hhx (hv ▸ hhx)
    have hp : Packing (inside G) {u,v} := by
      refine ⟨insert_subset xz (singleton_subset_iff.mpr yw),?_⟩
      intro a ha b hb hab
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact dis
      · exact dis.symm
      · exact (hab rfl).elim
    have lower := pack {u,v} hp hnon
    rw [card_pair ne] at lower
    simp only [biUnion_insert, singleton_biUnion] at lower
    have cross : ({x,y} : Finset V) ∈ hits (inside G) u ∩ hits (inside G) v := by
      apply mem_inter.mpr
      exact ⟨mem_filter.mpr ⟨he,not_disjoint_iff.mpr ⟨x,by simp [u],by simp⟩⟩,
        mem_filter.mpr ⟨he,not_disjoint_iff.mpr ⟨y,by simp [v],by simp⟩⟩⟩
    have hpos := card_pos.mpr ((show (hits (inside G) u ∩ hits (inside G) v).Nonempty from ⟨_,cross⟩))
    have heq := card_union_add_card_inter (hits (inside G) u) (hits (inside G) v)
    have cu := cap u xz
    have cv := cap v yw
    omega
  subst w
  have hzdeg := (mem_filter.mp xz).2 z (by simp)
  have hNz : G.neighborFinset z = {x,y} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hxz.symm
      · exact (G.mem_neighborFinset _ _).mpr hyw.symm
    · rw [card_pair hxy.ne]; exact hzdeg.le
  let K : Finset V := {x,y,z}
  have closed (a b : V) (ha : a ∈ K) (hab : G.Adj a b) : b ∈ K := by
    have hm := (G.mem_neighborFinset _ _).mpr hab
    simp only [K,mem_insert,mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl
    · rw [hNx] at hm; simp at hm; tauto
    · rw [hNy] at hm; simp at hm; tauto
    · rw [hNz] at hm; simp at hm; tauto
  have all (v : V) : v ∈ K := by
    obtain ⟨p⟩ := hc x v
    have step {a b : V} (q : G.Walk a b) : a ∈ K → b ∈ K := by
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (closed _ _ ha h)
    exact step p (by simp [K])
  exact ⟨x,y,z,hxy.ne,hxz.ne,hzy.symm,fun v => by simpa [K] using all v,hxy,hxz,hyw⟩

theorem conjecture_326 (G : SimpleGraph V) (hc : G.Connected) (hn : 1 < Fintype.card V)
    (m : ℕ) (hm : (∃ F, Packing (edgeSet G) F ∧ F.card = m) ∧
      ∀ F, Packing (edgeSet G) F → F.card ≤ m) (h : 3*m ≤ (inside G).card) : Parity.WellTotal G := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,all,a,b,c⟩ := triangle_forced G hc hn m hm h
  have complete {u v : V} (hne : u ≠ v) : G.Adj u v := by
    rcases all u with rfl | rfl | rfl <;> rcases all v with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | assumption | exact a.symm | exact b.symm | exact c.symm
  intro D hd E he
  obtain ⟨u,hu,_⟩ := hd.1 x
  obtain ⟨v,hv,huv⟩ := hd.1 u
  have pair (i j : V) (hij : i ≠ j) : Parity.Total G {i,j} := by
    intro t
    by_cases hti : t = i
    · exact ⟨j,by simp,hti ▸ complete hij⟩
    · exact ⟨i,by simp,complete hti⟩
  have subD : ({u,v} : Finset V) ⊆ D := insert_subset hu (singleton_subset_iff.mpr hv)
  have eq := Finset.Subset.antisymm (hd.2 _ subD (pair u v huv.ne)) subD
  obtain ⟨w,hw,_⟩ := he x
  obtain ⟨s,hs,hws⟩ := he w
  have subE : ({w,s} : Finset V) ⊆ E := insert_subset hw (singleton_subset_iff.mpr hs)
  simpa [eq,card_pair huv.ne,card_pair hws.ne] using card_le_card subE

end
end Autoproofs.DegreeTwo
