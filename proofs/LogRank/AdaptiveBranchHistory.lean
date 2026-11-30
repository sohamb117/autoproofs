import proofs.LogRank.UnrestrictedRowBranchHistory

/-! After two public messages, each cell may choose a row or column tree,
with independent characteristic choices at its cuts. -/

namespace LogRank.AdaptiveBranchHistory

open Matrix RankCutProtocol TwoMessageProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
variable {I : Type*} (F : I → Type*) [∀ i, Field (F i)]

theorem protocol {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq Y]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (tag : X → A) (reply : A → Y → B)
    (a b w d : ℕ) (hd : 4≤d) (ca : Fintype.card A ≤ 2^a) (cb : Fintype.card B ≤ 2^b)
    (localTrees : ∀ i j, Nonempty (RowCell tag i) → Nonempty (ColCell reply i j) →
      AdaptiveUnrestrictedBranch.tree F (cell M tag reply i j) w ∨ AdaptiveUnrestrictedBranch.tree F (cell M tag reply i j).transpose w)
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ a+b+((640*d*(d+1))/d.log2+2*w+2) ∧ ∀ x y,p.eval x y=M x y := by
  apply compose M tag reply a b _ ca cb
  intro i j rows cols
  let N := cell M tag reply i j
  have bin (x y) : N x y=0 ∨ N x y=1 := binary x.val y.val
  have dims : (N.map (Int.castRingHom ℝ)).rank ≤ 2^d :=
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val).trans rank
  rcases localTrees i j rows cols with row|col
  · exact UnrestrictedRowBranchHistory.arbitrary_fields F N bin w d hd row dims
  · have transposeDim : (N.transpose.map (Int.castRingHom ℝ)).rank ≤ 2^d := by
      change (N.map (Int.castRingHom ℝ)).transpose.rank ≤ _
      simpa only [Matrix.rank_transpose] using dims
    obtain ⟨q,hq,ev⟩ := UnrestrictedRowBranchHistory.arbitrary_fields F N.transpose (fun y x ↦ bin x y) w d hd col transposeDim
    exact ⟨ResidueProtocol.swap q,by simpa only [ResidueProtocol.swap_cost] using hq,
      fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ev y x)⟩

end LogRank.AdaptiveBranchHistory
