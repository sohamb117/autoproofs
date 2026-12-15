import Mathlib.Data.Finset.Card

/-! Balanced cuts of a rooted binary decomposition, marking any chosen
subset of its leaf labels. The same decomposition can be reused when the
set of marked labels changes. -/

namespace LogRank.RankWidthTree

inductive Tree (α : Type*) where
  | leaf (label : α)
  | fork (left right : Tree α)

namespace Tree

variable {α : Type*} [DecidableEq α]

/-- The labels in a subtree. -/
def leaves : Tree α → Finset α
  | .leaf label => {label}
  | .fork left right => left.leaves ∪ right.leaves

/-- The set of labels on the descendant side of an edge. -/
inductive EdgeCut : Tree α → Finset α → Prop where
  | left (L R : Tree α) : EdgeCut (.fork L R) L.leaves
  | right (L R : Tree α) : EdgeCut (.fork L R) R.leaves
  | downLeft {L R : Tree α} {S : Finset α} :
      EdgeCut L S → EdgeCut (.fork L R) S
  | downRight {L R : Tree α} {S : Finset α} :
      EdgeCut R S → EdgeCut (.fork L R) S

end Tree

private theorem edge_of_heavy {α : Type*} [DecidableEq α] (B : Finset α) (r : ℕ)
    (hr : 2 ≤ r) (T : Tree α) (heavy : 2*r < 3*(B ∩ T.leaves).card) :
    ∃ S, T.EdgeCut S ∧ r ≤ 3*(B ∩ S).card ∧ 3*(B ∩ S).card ≤ 2*r := by
  induction T with
  | leaf a =>
    have h := Finset.card_le_card (Finset.inter_subset_right : B ∩ {a} ⊆ {a})
    simp only [Finset.card_singleton] at h
    simp only [Tree.leaves] at heavy
    omega
  | fork L R ihL ihR =>
    by_cases hl : 2*r < 3*(B ∩ L.leaves).card
    · obtain ⟨S,hS,h⟩ := ihL hl
      exact ⟨S,.downLeft hS,h⟩
    by_cases hr' : 2*r < 3*(B ∩ R.leaves).card
    · obtain ⟨S,hS,h⟩ := ihR hr'
      exact ⟨S,.downRight hS,h⟩
    have hsum := Finset.card_union_le (B ∩ L.leaves) (B ∩ R.leaves)
    rw [Tree.leaves, Finset.inter_union_distrib_left] at heavy
    by_cases enough : r ≤ 3*(B ∩ L.leaves).card
    · exact ⟨_,.left L R,enough,by omega⟩
    · exact ⟨_,.right L R,by omega,by omega⟩

/-- An edge separates between one third and two thirds of any set of at
least two marked labels. -/
theorem balanced_edge {α : Type*} [DecidableEq α] (T : Tree α) (B : Finset α)
    (hB : B ⊆ T.leaves) (h : 2 ≤ B.card) :
    ∃ S, T.EdgeCut S ∧ B.card ≤ 3*(B ∩ S).card ∧ 3*(B ∩ S).card ≤ 2*B.card := by
  apply edge_of_heavy B B.card h T
  rw [Finset.inter_eq_left.mpr hB]
  omega

/-- Mark labels from an embedded index type, for example the row indices
of a submatrix inside a tree on all rows and columns. -/
theorem balanced_edge_map {α β : Type*} [DecidableEq α] (T : Tree α)
    (f : β ↪ α) (B : Finset β) (hB : B.map f ⊆ T.leaves) (h : 2 ≤ B.card) :
    ∃ S, T.EdgeCut S ∧ B.card ≤ 3*(B.filter (fun x ↦ f x ∈ S)).card ∧
      3*(B.filter (fun x ↦ f x ∈ S)).card ≤ 2*B.card := by
  obtain ⟨S,hS,lo,hi⟩ := balanced_edge T (B.map f) hB (by simpa using h)
  have mapped : (B.filter (fun x ↦ f x ∈ S)).map f = B.map f ∩ S := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hxS⟩
    · rintro ⟨⟨x,hx,rfl⟩,hxS⟩
      exact ⟨x,⟨hx,hxS⟩,rfl⟩
  rw [← mapped,Finset.card_map,Finset.card_map] at lo hi
  exact ⟨S,hS,lo,hi⟩

end LogRank.RankWidthTree
