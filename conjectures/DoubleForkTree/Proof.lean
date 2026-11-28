import conjectures.DoubleForkTree.Distance
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset

namespace Autoproofs.DoubleFork

open Finset
abbrev V := Fin 19

def attachment (x : V) : Nat := if x.val < 15 then x.val else if x.val < 17 then 0 else 14
def offSpine (x : V) : Nat := if x.val < 15 then 0 else 1
def d (x y : V) : Nat := if x = y then 0 else
  (attachment x - attachment y) + (attachment y - attachment x) + offSpine x + offSpine y

def G : SimpleGraph V where
  Adj x y := d x y = 1
  symm := by unfold Symmetric; decide
  loopless := by unfold Irreflexive; decide
def Sqr : SimpleGraph V where
  Adj x y := x ≠ y ∧ d x y ≤ 2
  symm := by unfold Symmetric; decide
  loopless := by unfold Irreflexive; decide
instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ = 1))
instance : DecidableRel Sqr.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ d x y ≤ 2))

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem metric : G.Connected ∧ ∀ x y, G.dist x y = d x y :=
  Distance.exactDistance G d ⟨by decide, by decide, by decide⟩
def ds (x y : V) := (d x y + 1) / 2
theorem squareMetric : Sqr.Connected ∧ ∀ x y, Sqr.dist x y = ds x y :=
  Distance.exactDistance Sqr ds ⟨by decide, by decide, by decide⟩
theorem square_is_square (x y : V) : Sqr.Adj x y ↔ x ≠ y ∧ G.dist x y ≤ 2 := by
  rw [metric.2]; rfl

def maxVertices := univ.filter (fun x : V => ∀ y, Sqr.degree y ≤ Sqr.degree x)
theorem maxima : maxVertices = {1,13} := by decide +kernel

theorem minSquareDistance :
    (∃ x ∈ maxVertices, ∃ y ∈ maxVertices, x ≠ y ∧ Sqr.dist x y = 6) ∧
    (∀ x ∈ maxVertices, ∀ y ∈ maxVertices, x ≠ y → 6 ≤ Sqr.dist x y) := by
  simp only [squareMetric.2, maxima]
  decide +kernel

def Ideal : Finset V := {1,3,5,7,9,11,13,15,16,17,18}
def Indep (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y
theorem idealIndependent : Indep Ideal := by unfold Indep; decide

/-- For each target in Ideal, an eleven-clique partition making that target a singleton. -/
def cell : V → V → Fin 11 := ![
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,4,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,4,5,5,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,4,5,5,6,6,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,4,5,5,6,6,7,7,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,4,5,5,6,6,7,7,8,8,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,4,5,5,6,6,7,7,8,8,9,9,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,1,0,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,3,2],
  ![0,4,5,5,6,6,7,7,8,8,9,9,10,10,2,0,1,2,3]]
theorem partitionCertificate : ∀ z ∈ Ideal,
    (∀ x y, cell z x = cell z y → x = y ∨ G.Adj x y) ∧
    (∀ x, cell z x = cell z z → x = z) := by decide +kernel

theorem uniqueLarge (S : Finset V) (hi : Indep S) (hs : 11 ≤ S.card) : S = Ideal := by
  have inj (z : V) (hz : z ∈ Ideal) : Set.InjOn (cell z) S := by
    intro x hx y hy he
    exact ((partitionCertificate z hz).1 x y he).resolve_right (hi x hx y hy)
  have hall : Ideal ⊆ S := by
    intro z hz
    by_contra hn
    have him : S.image (cell z) ⊆ univ.erase (cell z z) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
      exact mem_erase.mpr ⟨fun he => hn ((partitionCertificate z hz).2 x he ▸ hx), mem_univ _⟩
    have h := card_le_card him
    rw [card_image_of_injOn (inj z hz), card_erase_of_mem (mem_univ _)] at h
    change S.card ≤ 11 - 1 at h
    omega
  have z0 : (1 : V) ∈ Ideal := by decide
  have hcard := card_le_univ (S.image (cell 1))
  rw [card_image_of_injOn (inj 1 z0)] at hcard
  have size : Ideal.card = 11 := by decide
  exact (eq_of_subset_of_card_le hall (by rw [size]; exact hcard)).symm

theorem uniqueMaximum :
    ∃! S : Finset V, Indep S ∧ ∀ T, Indep T → T.card ≤ S.card := by
  have size : Ideal.card = 11 := by decide
  refine ⟨Ideal, ⟨idealIndependent, ?_⟩, ?_⟩
  · intro T ht
    by_contra h
    have he := uniqueLarge T ht (by omega)
    exact h (he ▸ le_rfl)
  · intro T h
    exact uniqueLarge T h.1 (size ▸ h.2 Ideal idealIndependent)

/-- An induced path is an injective vertex sequence where adjacency is precisely consecutivity. -/
def InducedPath (k : Nat) : Prop := ∃ f : Fin k ↪ V, ∀ i j,
  G.Adj (f i) (f j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

private theorem missingFork {k : Nat} (f : Fin k ↪ V) (h : ∀ i j,
    G.Adj (f i) (f j) ↔ (i.val+1=j.val ∨ j.val+1=i.val))
    (a b c e : V) (hab : G.Adj a b) (hac : G.Adj a c) (hae : G.Adj a e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ∃ v ∈ ({a,b,c,e} : Finset V), v ∉ univ.image f := by
  classical
  by_contra! hn
  obtain ⟨i, _, hi⟩ := mem_image.mp (hn a (by simp))
  obtain ⟨j, _, hj⟩ := mem_image.mp (hn b (by simp))
  obtain ⟨l, _, hl⟩ := mem_image.mp (hn c (by simp))
  obtain ⟨m, _, hm⟩ := mem_image.mp (hn e (by simp))
  subst a b c e
  have hj' := (h i j).mp hab
  have hl' := (h i l).mp hac
  have hm' := (h i m).mp hae
  have jne : j.val ≠ l.val := fun he => hbc (congrArg f (Fin.ext he))
  have jme : j.val ≠ m.val := fun he => hbe (congrArg f (Fin.ext he))
  have lme : l.val ≠ m.val := fun he => hce (congrArg f (Fin.ext he))
  omega

theorem pathBound (k : Nat) (hk : InducedPath k) : k ≤ 17 := by
  obtain ⟨f,hf⟩ := hk
  obtain ⟨x,hx,hx'⟩ := missingFork f hf 0 1 15 16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨y,hy,hy'⟩ := missingFork f hf 14 13 17 18 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have dis : Disjoint ({0,1,15,16} : Finset V) {14,13,17,18} := by decide
  have hne : x ≠ y := fun he => Finset.disjoint_left.mp dis hx (he ▸ hy)
  have hsub : univ.image f ⊆ (univ : Finset V) \ {x,y} := by
    intro z hz
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl)
    · exact hx' hz
    · exact hy' hz
  have hc := card_le_card hsub
  rw [card_image_of_injective _ f.injective, card_sdiff (subset_univ _), card_pair hne] at hc
  simpa using hc

/-- Exact numerical data of the witness, including a longest path. -/
theorem witness_tree : G.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨metric.1,?_⟩
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,Nat.card_eq_fintype_card]
  decide +kernel

private def pathVertex (i : Fin 17) : V :=
  if i.val = 0 then 15 else if i.val = 16 then 17 else ⟨i.val-1,by omega⟩

theorem longest_path : InducedPath 17 ∧ ∀ k, InducedPath k → k ≤ 17 := by
  have hi : Function.Injective pathVertex := by unfold Function.Injective; decide +kernel
  refine ⟨⟨⟨pathVertex,hi⟩,?_⟩,pathBound⟩
  change ∀ i j, G.Adj (pathVertex i) (pathVertex j) ↔ (i.val+1=j.val ∨ j.val+1=i.val)
  decide +kernel

theorem conjecture_138_false :
    (∃! S : Finset V, Indep S ∧ ∀ T, Indep T → T.card ≤ S.card) ∧
    (∀ x ∈ maxVertices, ∀ y ∈ maxVertices, x ≠ y → 6 ≤ Sqr.dist x y) ∧
    ¬ ∃ k, (2+1)*6 ≤ k ∧ InducedPath k := by
  refine ⟨uniqueMaximum, minSquareDistance.2, ?_⟩
  rintro ⟨k,h,hp⟩
  have := pathBound k hp
  omega

end Autoproofs.DoubleFork
