import proofs.LogRank.OneSidedCutRank

/-! Column pairs with a common row-dependent multiplier become scalar
multiples on each level set of that multiplier. The global excess rank
of the paired columns is therefore lost on every such row restriction. -/

namespace LogRank.MultiplicativeFoldRank

open Matrix Finset Submodule RankWidthDrop RankCutProtocol

variable {X Y I K : Type*} [Field K]

abbrev base (M : Matrix X Y K) (c : I → Y) := M.submatrix id c
abbrev paired (M : Matrix X Y K) (c e : I → Y) := M.submatrix id (Sum.elim c e)
abbrev restricted (M : Matrix X Y K) (S : Finset X) := M.submatrix (Subtype.val : S → X) id

def cell [Fintype X] [DecidableEq K] (χ : X → K) (b : K) : Finset X := univ.filter (fun x ↦ χ x=b)

variable [Fintype X] [Fintype Y] [Fintype I]

/-- On a set of rows where the multiplier is b, folding the extra copies
preserves only the rank of the base columns. The lists can repeat labels. -/
theorem rank_drop_on (M : Matrix X Y K) (χ : X → K) (c e : I → Y)
    (relation : ∀ x i,M x (e i) = χ x*M x (c i)) (S : Finset X) (b : K)
    (constant : ∀ x∈S,χ x=b) :
    (restricted M S).rank + (paired M c e).rank ≤ M.rank + (base M c).rank := by
  classical
  let cols := univ.image (Sum.elim c e)
  let N := (base M c).submatrix (Subtype.val : S→X) id
  let V := span K (Set.range N.col)
  have span_pair : span K (Set.range (sectionMatrix M S cols).col) ≤ V := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,_,eqn⟩ := mem_image.mp j.property
    cases i with
    | inl i =>
      have same : (sectionMatrix M S cols).col j=N.col i := by
        funext x
        change M x.val j.val = M x.val (c i)
        rw [← eqn]
        rfl
      exact same ▸ (subset_span ⟨i,rfl⟩)
    | inr i =>
      have multiple : (sectionMatrix M S cols).col j = b • N.col i := by
        funext x
        change M x.val j.val=b*M x.val (c i)
        change e i=j.val at eqn
        rw [← eqn,relation,constant x.val x.property]
      rw [multiple]
      exact V.smul_mem b (subset_span ⟨i,rfl⟩)
  have local_pair : blockRank M S cols ≤ (base M c).rank := calc
    _ = Module.finrank K (span K (Set.range (sectionMatrix M S cols).col)) := Matrix.rank_eq_finrank_span_cols _
    _ ≤ Module.finrank K V := Submodule.finrank_mono span_pair
    _ = N.rank := N.rank_eq_finrank_span_cols.symm
    _ ≤ _ := IntegerRankReduction.submatrix_le (base M c) (Subtype.val : S→X) id
  have cut := OneSidedCutRank.diagonals M univ univ (subset_univ S) (Finset.Subset.refl univ)
    (Finset.Subset.refl univ) (subset_univ cols)
  have left : (restricted M S).rank ≤ blockRank M S univ := IntegerRankReduction.submatrix_le
    (sectionMatrix M S univ) id (fun y : Y ↦ ⟨y,mem_univ _⟩)
  let selectCol (i : I⊕I) : cols := ⟨Sum.elim c e i,mem_image_of_mem _ (mem_univ i)⟩
  have right : (paired M c e).rank ≤ blockRank M univ cols := IntegerRankReduction.submatrix_le
    (sectionMatrix M univ cols) (fun x : X ↦ ⟨x,mem_univ _⟩) selectCol
  have whole : blockRank M univ univ ≤ M.rank := IntegerRankReduction.submatrix_le M Subtype.val Subtype.val
  exact (Nat.add_le_add left right).trans (cut.trans (Nat.add_le_add whole ((min_le_left _ _).trans local_pair)))

theorem rank_drop [DecidableEq K] (M : Matrix X Y K) (χ : X → K) (c e : I → Y)
    (relation : ∀ x i,M x (e i)=χ x*M x (c i)) (b : K) :
    (restricted M (cell χ b)).rank + (paired M c e).rank ≤ M.rank+(base M c).rank :=
  rank_drop_on M χ c e relation (cell χ b) b (fun _ hx ↦ (mem_filter.mp hx).2)

/-- Any finite family of rows contained in a level set inherits the same
loss, even when the indexing map repeats rows. -/
theorem rank_drop_map {U : Type*} [Fintype U] (M : Matrix X Y K) (χ : X → K) (c e : I → Y)
    (relation : ∀ x i,M x (e i)=χ x*M x (c i)) (b : K) (f : U → X) (mono : ∀ u,χ (f u)=b) :
    (M.submatrix f id).rank + (paired M c e).rank ≤ M.rank+(base M c).rank := by
  classical
  let into (u : U) : cell χ b := ⟨f u,mem_filter.mpr ⟨mem_univ _,mono u⟩⟩
  have small : (M.submatrix f id).rank ≤ (restricted M (cell χ b)).rank :=
    IntegerRankReduction.submatrix_le (restricted M (cell χ b)) into id
  exact (Nat.add_le_add_right small _).trans (rank_drop M χ c e relation b)

/-- The loss can also be read directly as a natural-number difference. -/
theorem rank_loss [DecidableEq K] (M : Matrix X Y K) (χ : X → K) (c e : I → Y)
    (relation : ∀ x i,M x (e i)=χ x*M x (c i)) (b : K) :
    (restricted M (cell χ b)).rank + ((paired M c e).rank-(base M c).rank) ≤ M.rank := by
  have cont : (base M c).rank ≤ (paired M c e).rank :=
    IntegerRankReduction.submatrix_le (paired M c e) id (Sum.inl : I→I⊕I)
  have bound := rank_drop M χ c e relation b
  omega

end LogRank.MultiplicativeFoldRank
