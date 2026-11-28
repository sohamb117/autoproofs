import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

namespace Autoproofs.Neighborhood

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Indep (I : Finset V) := ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

def DomOn (D H : Finset V) := D ⊆ H ∧ ∀ x ∈ H, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

/-- Proved for the open neighborhood of an arbitrary set, including the set of
maximum-degree vertices in Conjecture 3.1. -/
theorem disjoint_domination (S H : Finset V)
    (hH : ∀ x, x ∈ H ↔ ∃ s ∈ S, G.Adj x s) :
    ∃ I D : Finset V, Indep G I ∧ DomOn G I Finset.univ ∧ DomOn G D H ∧
      Disjoint I D ∧ I.card + D.card ≤ Fintype.card V := by
  classical
  let T := S \ H
  have hT : Indep G T := by
    intro x hx y hy hxy
    exact (Finset.mem_sdiff.mp hx).2 ((hH x).2 ⟨y, (Finset.mem_sdiff.mp hy).1, hxy⟩)
  obtain ⟨I, hTI, hI⟩ := Finite.exists_le_maximal (p := Indep G) (a := T) hT
  have hInd := hI.1
  have hDom : DomOn G I Finset.univ := by
    refine ⟨Finset.subset_univ _, ?_⟩
    intro x _
    by_cases hx : x ∈ I
    · exact Or.inl hx
    · right
      by_contra hn
      have hIns : Indep G (insert x I) := by
        intro a ha b hb hab
        by_cases ax : a = x
        · subst a
          have hbI := (Finset.mem_insert.mp hb).resolve_left hab.ne.symm
          exact hn ⟨b, hbI, hab⟩
        · have haI := (Finset.mem_insert.mp ha).resolve_left ax
          by_cases bx : b = x
          · subst b
            exact hn ⟨a, haI, hab.symm⟩
          · exact hInd a haI b ((Finset.mem_insert.mp hb).resolve_left bx) hab
      exact hx ((hI.2 hIns (Finset.subset_insert _ _)) (Finset.mem_insert_self _ _))
  let D := H \ I
  have hD : DomOn G D H := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro x hx
    by_cases hxi : x ∈ I
    · right
      obtain ⟨s, hs, hxs⟩ := (hH x).1 hx
      have hsI : s ∉ I := fun hh => hInd x hxi s hh hxs
      have hsH : s ∈ H := by
        exact Classical.byContradiction (fun hnot => hsI (hTI (Finset.mem_sdiff.mpr ⟨hs, hnot⟩)))
      exact ⟨s, Finset.mem_sdiff.mpr ⟨hsH, hsI⟩, hxs⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxi⟩)
  have hd : Disjoint I D := Finset.disjoint_left.mpr fun _ hi hd =>
    (Finset.mem_sdiff.mp hd).2 hi
  refine ⟨I, D, hInd, hDom, hD, hd, ?_⟩
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_univ _

/-- A minimum cardinality is witnessed and bounds every feasible cardinality. -/
def IsMinimum (P : Finset V → Prop) (k : ℕ) :=
  (∃ X, P X ∧ X.card = k) ∧ ∀ X, P X → k ≤ X.card

theorem conjecture_3_1 (S H : Finset V)
    (hH : ∀ x, x ∈ H ↔ ∃ s ∈ S, G.Adj x s) (i g : ℕ)
    (hi : IsMinimum (fun I => Indep G I ∧ DomOn G I Finset.univ) i)
    (hg : IsMinimum (fun D => DomOn G D H) g) : i ≤ Fintype.card V - g := by
  obtain ⟨I, D, h1, h2, h3, _, h4⟩ := disjoint_domination G S H hH
  have := hi.2 I ⟨h1, h2⟩
  have := hg.2 D h3
  omega

end Autoproofs.Neighborhood
