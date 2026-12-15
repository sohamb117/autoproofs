import proofs.LogRank.RankCutProtocol
import proofs.LogRank.RankWidthTree
import proofs.LogRank.IntegerRankReduction

/-! A binary edge decomposition with low crossing ranks supplies balanced
rank-decreasing cuts in every current input rectangle. -/

namespace LogRank.RankWidthDrop

open Matrix Submodule LogRank.RankWidthTree
open RankCutProtocol (sectionMatrix)

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]
variable [DecidableEq X] [DecidableEq Y]

noncomputable abbrev blockRank (M : Matrix X Y K) (P : Finset X) (Q : Finset Y) :=
  (sectionMatrix M P Q).rank

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem rank_mono (M : Matrix X Y K) {P P' : Finset X} {Q Q' : Finset Y}
    (hp : P ⊆ P') (hq : Q ⊆ Q') : blockRank M P Q ≤ blockRank M P' Q' :=
  IntegerRankReduction.submatrix_le (sectionMatrix M P' Q')
    (fun x : P ↦ (⟨x.val,hp x.property⟩ : P')) (fun y : Q ↦ (⟨y.val,hq y.property⟩ : Q'))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A spanning set of original row labels of cardinality equal to the rank. -/
theorem row_labels (M : Matrix X Y K) (P : Finset X) (Q : Finset Y) :
    ∃ B ⊆ P, B.card = blockRank M P Q ∧
      ∀ W : Submodule K (Q → K), (∀ x ∈ B, (fun y : Q ↦ M x y.val) ∈ W) →
        ∀ x ∈ P, (fun y : Q ↦ M x y.val) ∈ W := by
  classical
  let A := sectionMatrix M P Q
  obtain ⟨v,hv,hspan,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose idx hi using hv
  let f : Fin (Module.finrank K (span K (Set.range A.row))) ↪ X :=
    ⟨fun i ↦ (idx i).val,fun i j he ↦ ind.injective (by rw [← hi i,← hi j,Subtype.ext he])⟩
  let B := Finset.univ.map f
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact (idx i).property
  · simp only [B,Finset.card_map,Finset.card_univ,Fintype.card_fin]
    exact A.rank_eq_finrank_span_row.symm
  · intro W hW x hx
    have sub : span K (Set.range v) ≤ W := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [← hi]
      exact hW ((idx i).val) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [hspan] at sub
    exact sub (subset_span ⟨(⟨x,hx⟩ : P),rfl⟩)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem diagonal (M : Matrix X Y K) (P B L : Finset X) (Q S : Finset Y)
    (hB : B ⊆ P) (hL : L ⊆ P) (hS : S ⊆ Q)
    (spans : ∀ W : Submodule K (Q → K), (∀ x ∈ B, (fun y : Q ↦ M x y.val) ∈ W) →
        ∀ x ∈ P, (fun y : Q ↦ M x y.val) ∈ W) :
    blockRank M L S ≤ (B ∩ L).card + blockRank M (P \ L) S := by
  classical
  let I := B ∩ L
  let part (x : I) : S → K := fun y ↦ M x.val y.val
  let C := sectionMatrix M (P \ L) S
  let A := span K (Set.range part)
  let D := span K (Set.range C.row)
  let proj : (Q → K) →ₗ[K] (S → K) :=
    { toFun := fun v y ↦ v ⟨y.val,hS y.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have each (x : X) (hx : x ∈ B) : (fun y : Q ↦ M x y.val) ∈ (A ⊔ D).comap proj := by
    change (fun y : S ↦ M x y.val) ∈ A ⊔ D
    by_cases loc : x ∈ L
    · exact (show A ≤ A ⊔ D from le_sup_left) (subset_span ⟨(⟨x,Finset.mem_inter.mpr ⟨hx,loc⟩⟩ : I),rfl⟩)
    · exact (show D ≤ A ⊔ D from le_sup_right) (subset_span ⟨(⟨x,Finset.mem_sdiff.mpr ⟨hB hx,loc⟩⟩ : ↥(P \ L)),rfl⟩)
  have small : span K (Set.range (sectionMatrix M L S).row) ≤ A ⊔ D := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact spans ((A ⊔ D).comap proj) each x.val (hL x.property)
  have dimA : Module.finrank K A ≤ I.card := by
    calc _ ≤ (Set.range part).toFinset.card := finrank_span_le_card _
         _ ≤ _ := by simpa only [Set.toFinset_card,Fintype.card_coe] using Fintype.card_range_le part
  change (sectionMatrix M L S).rank ≤ _
  rw [Matrix.rank_eq_finrank_span_row]
  apply (Submodule.finrank_mono small).trans
  apply (Submodule.finrank_add_le_finrank_add_finrank A D).trans
  exact Nat.add_le_add dimA C.rank_eq_finrank_span_row.symm.le

def rowSide (s : Finset (X ⊕ Y)) : Finset X := Finset.univ.filter (fun x ↦ Sum.inl x ∈ s)
def colSide (s : Finset (X ⊕ Y)) : Finset Y := Finset.univ.filter (fun y ↦ Sum.inr y ∈ s)

/-- Each of the two orientations across an edge has rank at most w. The
usual cut-rank of a bipartite graph bounds both of these blocks. -/
def Width (M : Matrix X Y K) (T : RankWidthTree.Tree (X ⊕ Y)) (w : ℕ) : Prop :=
  ∀ s, T.EdgeCut s → blockRank M (rowSide s) (Finset.univ \ colSide s) ≤ w ∧
    blockRank M (Finset.univ \ rowSide s) (colSide s) ≤ w

/-- Adjacency matrix on row and column vertices of the bipartite graph. -/
def adjacency (M : Matrix X Y K) : Matrix (X ⊕ Y) (X ⊕ Y) K
  | .inl x,.inr y | .inr y,.inl x => M x y
  | _,_ => 0

/-- The usual adjacency cut-rank bounds each oriented crossing block. -/
theorem width_of_adjacency (M : Matrix X Y K) (T : RankWidthTree.Tree (X ⊕ Y)) (w : ℕ)
    (cuts : ∀ s, T.EdgeCut s → blockRank (adjacency M) s (Finset.univ \ s) ≤ w) :
    Width M T w := by
  classical
  intro s edge
  let C := sectionMatrix (adjacency M) s (Finset.univ \ s)
  let lr (x : rowSide s) : s := ⟨Sum.inl x.val,(Finset.mem_filter.mp x.property).2⟩
  let lc (y : colSide s) : s := ⟨Sum.inr y.val,(Finset.mem_filter.mp y.property).2⟩
  let rr (x : ↥(Finset.univ \ rowSide s)) : ↥(Finset.univ \ s) :=
    ⟨Sum.inl x.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hx ↦ (Finset.mem_sdiff.mp x.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)⟩⟩
  let rc (y : ↥(Finset.univ \ colSide s)) : ↥(Finset.univ \ s) :=
    ⟨Sum.inr y.val,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hy ↦ (Finset.mem_sdiff.mp y.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩⟩
  constructor
  · exact (IntegerRankReduction.submatrix_le C lr rc).trans (cuts s edge)
  · have e := (IntegerRankReduction.submatrix_le C lc rr).trans (cuts s edge)
    change (sectionMatrix M (Finset.univ \ rowSide s) (colSide s)).transpose.rank ≤ w at e
    simpa only [Matrix.rank_transpose] using e

theorem cut_on_restriction (M : Matrix X Y K) (T : RankWidthTree.Tree (X ⊕ Y))
    (cover : ∀ x, Sum.inl x ∈ T.leaves) (w : ℕ) (width : Width M T w) (P : Finset X) (Q : Finset Y)
    (hr : 2 ≤ blockRank M P Q) :
    ∃ L ⊆ P, ∃ S ⊆ Q, blockRank M L (Q \ S) ≤ w ∧ blockRank M (P \ L) S ≤ w ∧
      3*blockRank M L S ≤ 2*blockRank M P Q+3*w ∧
      3*blockRank M (P \ L) (Q \ S) ≤ 2*blockRank M P Q+3*w := by
  classical
  obtain ⟨B,hB,hCard,spans⟩ := row_labels M P Q
  let inj : X ↪ X ⊕ Y := Function.Embedding.inl
  have cov : B.map inj ⊆ T.leaves := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
    exact cover x
  obtain ⟨s,edge,lo,hi⟩ := balanced_edge_map T inj B cov (hCard.symm ▸ hr)
  let L := P ∩ rowSide s
  let S := Q ∩ colSide s
  have hL : L ⊆ P := Finset.inter_subset_left
  have hS : S ⊆ Q := Finset.inter_subset_left
  have per := width s edge
  have xcross : blockRank M L (Q \ S) ≤ w := by
    apply le_trans (rank_mono M (Finset.inter_subset_right (s₂:=rowSide s)) _) per.1
    intro y hy
    simp [S] at hy ⊢
    exact hy.2
  have ycross : blockRank M (P \ L) S ≤ w := by
    apply le_trans (rank_mono M _ (Finset.inter_subset_right (s₂:=colSide s))) per.2
    intro x hx
    simp [L] at hx ⊢
    exact hx.2
  have leftB : B ∩ L = B.filter (fun x ↦ inj x ∈ s) := by
    ext x
    simp only [L,rowSide,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩, fun h ↦ ⟨h.1,hB h.1,h.2⟩⟩
  have rightB : B ∩ (P \ L) = B.filter (fun x ↦ ¬ inj x ∈ s) := by
    ext x
    simp only [L,rowSide,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h ↦ ⟨h.1,fun c ↦ h.2.2 ⟨h.2.1,c⟩⟩, fun h ↦ ⟨h.1,hB h.1, fun c ↦ h.2 c.2⟩⟩
  have eqn : P \ (P \ L) = L := by ext x; simp [L]
  have dl := diagonal M P B L Q S hB hL hS spans
  have dr := diagonal M P B (P \ L) Q (Q \ S) hB Finset.sdiff_subset Finset.sdiff_subset spans
  rw [leftB] at dl
  rw [rightB,eqn] at dr
  have count := Finset.filter_card_add_filter_neg_card_eq_card (s:=B) (fun x ↦ inj x ∈ s)
  exact ⟨L,hL,S,hS,xcross,ycross,by omega,by omega⟩

end LogRank.RankWidthDrop
