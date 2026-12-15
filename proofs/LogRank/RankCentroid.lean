import proofs.LogRank.RankWidthTree
import Mathlib.Tactic.DeriveFintype

/-! A minimal heavy branch partitions all labels into three light parts
whenever the complement of a heavy edge is light. -/

namespace LogRank.RankCentroid

open RankWidthTree
variable {Z : Type*} [DecidableEq Z]

private theorem minimal_heavy (heavy : Finset Z → Prop) (small : ∀ z, ¬ heavy {z})
    (T : RankWidthTree.Tree Z) (hT : heavy T.leaves) :
    ∃ A B, T.EdgeCut A ∧ T.EdgeCut B ∧ (A ∪ B = T.leaves ∨ T.EdgeCut (A ∪ B)) ∧
      heavy (A ∪ B) ∧ ¬ heavy A ∧ ¬ heavy B := by
  classical
  induction T with
  | leaf a => exact (small a hT).elim
  | fork l r il ir =>
    by_cases hl : heavy l.leaves
    · obtain ⟨A,B,lc,rc,where_,hh,ha,hb⟩ := il hl
      refine ⟨A,B,.downLeft lc,.downLeft rc,Or.inr ?_,hh,ha,hb⟩
      rcases where_ with top|sub
      · rw [top]
        exact .left l r
      · exact .downLeft sub
    by_cases hr : heavy r.leaves
    · obtain ⟨A,B,lc,rc,where_,hh,ha,hb⟩ := ir hr
      refine ⟨A,B,.downRight lc,.downRight rc,Or.inr ?_,hh,ha,hb⟩
      rcases where_ with top|sub
      · rw [top]
        exact .right l r
      · exact .downRight sub
    exact ⟨l.leaves,r.leaves,.left l r,.right l r,Or.inl rfl,hT,hl,hr⟩

inductive Region where
  | left | right | outside
  deriving DecidableEq, Fintype

def classify (A B : Finset Z) (z : Z) : Region :=
  if z ∈ A then .left else if z ∈ B then .right else .outside

def part [Fintype Z] (A B : Finset Z) : Region → Finset Z
  | .left => A
  | .right => B \ A
  | .outside => Finset.univ \ (A ∪ B)

theorem mem_part [Fintype Z] (A B : Finset Z) (z : Z) (i : Region) :
    classify A B z = i ↔ z ∈ part A B i := by
  cases i <;> by_cases a : z∈A <;> by_cases b : z∈B <;> simp [classify,part,a,b]

/-- Distinct regions can always be separated by a single original edge. -/
theorem separated [Fintype Z] (T : RankWidthTree.Tree Z) (A B : Finset Z) (ha : T.EdgeCut A) (hb : T.EdgeCut B)
    (i j : Region) (ne : i ≠ j) :
    ∃ s, T.EdgeCut s ∧ ((part A B i ⊆ s ∧ part A B j ⊆ Finset.univ \ s) ∨
      (part A B j ⊆ s ∧ part A B i ⊆ Finset.univ \ s)) := by
  have ra : B \ A ⊆ Finset.univ \ A := fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hz).2⟩
  have oa : Finset.univ \ (A ∪ B) ⊆ Finset.univ \ A := fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ h)⟩
  have ob : Finset.univ \ (A ∪ B) ⊆ Finset.univ \ B := fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ h)⟩
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact ⟨A,ha,Or.inl ⟨Finset.Subset.rfl,ra⟩⟩
  · exact ⟨A,ha,Or.inl ⟨Finset.Subset.rfl,oa⟩⟩
  · exact ⟨A,ha,Or.inr ⟨Finset.Subset.rfl,ra⟩⟩
  · exact (ne rfl).elim
  · exact ⟨B,hb,Or.inl ⟨Finset.sdiff_subset,ob⟩⟩
  · exact ⟨A,ha,Or.inr ⟨Finset.Subset.rfl,oa⟩⟩
  · exact ⟨B,hb,Or.inr ⟨Finset.sdiff_subset,ob⟩⟩
  · exact (ne rfl).elim

theorem centroid_with_union [Fintype Z] (T : RankWidthTree.Tree Z) (cover : T.leaves = Finset.univ)
    (heavy : Finset Z → Prop) (upward : ∀ {u v}, u ⊆ v → heavy u → heavy v)
    (large : heavy Finset.univ) (small : ∀ z, ¬ heavy {z}) (empty : ¬heavy ∅)
    (opposite : ∀ s, T.EdgeCut s → heavy s → ¬heavy (Finset.univ \ s)) :
    ∃ A B, T.EdgeCut A ∧ T.EdgeCut B ∧ (A ∪ B = T.leaves ∨ T.EdgeCut (A ∪ B)) ∧ ∀ i, ¬heavy (part A B i) := by
  obtain ⟨A,B,ha,hb,loc,unionHeavy,left,right⟩ := minimal_heavy heavy small T (cover ▸ large)
  refine ⟨A,B,ha,hb,loc,?_⟩
  intro i
  cases i with
  | left => exact left
  | right => exact fun bad ↦ right (upward Finset.sdiff_subset bad)
  | outside =>
    rcases loc with root|h
    · simpa [part,root,cover] using empty
    · exact opposite _ h unionHeavy

theorem centroid [Fintype Z] (T : RankWidthTree.Tree Z) (cover : T.leaves = Finset.univ)
    (heavy : Finset Z → Prop) (upward : ∀ {u v}, u ⊆ v → heavy u → heavy v)
    (large : heavy Finset.univ) (small : ∀ z, ¬ heavy {z}) (empty : ¬heavy ∅)
    (opposite : ∀ s, T.EdgeCut s → heavy s → ¬heavy (Finset.univ \ s)) :
    ∃ A B, T.EdgeCut A ∧ T.EdgeCut B ∧ ∀ i, ¬heavy (part A B i) := by
  obtain ⟨A,B,ha,hb,_,light⟩ := centroid_with_union T cover heavy upward large small empty opposite
  exact ⟨A,B,ha,hb,light⟩

end LogRank.RankCentroid
