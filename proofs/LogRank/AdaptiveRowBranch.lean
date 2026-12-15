import proofs.LogRank.RowBranchProtocol

/-! The player whose matroid has small width can be chosen after an
interactive pair of coarse announcements. -/

namespace LogRank.AdaptiveRowBranch

open Matrix SpanOverlapCut RankWidthTree UniversalCompletion TwoMessageProtocol

variable {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]

/-- Each tree cut may select a field. Its width is always measured using
the rows and all columns of this particular matrix. -/
def rowTree {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℤ) (w : ℕ) : Prop :=
  ∃ T : RankWidthTree.Tree X, T.leaves=Finset.univ ∧ ∀ s, T.EdgeCut s → ∃ i,
    let R := M.map (Int.castRingHom (F i))
    rowRank R s+rowRank R (Finset.univ \ s) ≤ R.rank+w

private theorem direct {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
      (w d : ℕ) (N : Matrix A B ℤ) (bin : ∀ x y,N x y=0 ∨ N x y=1)
      (low : rowTree F N w) (cap : (N.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
      ∃ p : Protocol A B, p.cost ≤ Fintype.card I*d+w+3 ∧ ∀ x y,p.eval x y=N x y := by
    obtain ⟨T,cover,cut⟩ := low
    simpa using RowBranchProtocol.protocol F N bin T cover w (fun _ ↦ d) cut
      (fun i ↦ (IntegerRankReduction.cast_rank_le N (F i) ℝ).trans cap)

/-- A cell may choose which player names a profile, using the same finite
list of fields with the same width parameter. -/
theorem either {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1) (w d : ℕ)
    (h : rowTree F M w ∨ rowTree F M.transpose w) (rank : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ Fintype.card I*d+w+3 ∧ ∀ x y, p.eval x y=M x y := by
  rcases h with row|col
  · exact direct F w d M binary row rank
  · obtain ⟨p,hp,ev⟩ := direct F w d M.transpose (fun y x ↦ binary x y) col
      (by change (M.map (Int.castRingHom ℝ)).transpose.rank ≤ _; simpa only [Matrix.rank_transpose] using rank)
    exact ⟨ResidueProtocol.swap p,by simpa only [ResidueProtocol.swap_cost] using hp,
      fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ev y x)⟩

/-- Alice's class is public before Bob classifies his input. Every resulting
nonempty cell may select a different player and a different decomposition. -/
theorem protocol {X Y A B : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (tag : X → A) (reply : A → Y → B)
    (a b w d : ℕ) (hs : Fintype.card A ≤ 2^a) (ht : Fintype.card B ≤ 2^b)
    (localTree : ∀ i j, Nonempty (RowCell tag i) → Nonempty (ColCell reply i j) →
      rowTree F (cell M tag reply i j) w ∨ rowTree F (cell M tag reply i j).transpose w)
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ a+b+(Fintype.card I*d+w+3) ∧ ∀ x y,p.eval x y=M x y := by
  apply compose M tag reply a b _ hs ht
  intro i j rows cols
  exact either F _ (fun x y ↦ binary x.val y.val) w d (localTree i j rows cols)
    ((IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val).trans rank)

end LogRank.AdaptiveRowBranch
