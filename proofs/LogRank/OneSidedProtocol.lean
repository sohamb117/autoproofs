import proofs.LogRank.CentroidProtocol
import proofs.LogRank.OneSidedCutRank

/-! Only one direction of each crossing needs low rank. The other may
instead have few distinct rows or few distinct columns. -/

namespace LogRank.OneSidedProtocol

open Matrix RankWidthDrop RankCutProtocol CentroidProtocol XorCoverProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def MinWidth (K : Type*) [Field K] (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) (w : ℕ) : Prop :=
  ∀ s, T.EdgeCut s →
    min (rk K M (rowSide s) (Finset.univ \ colSide s)) (rk K M (Finset.univ \ rowSide s) (colSide s)) ≤ w

theorem diagonal_defect (K : Type*) [Field K] (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) (w : ℕ)
    (low : MinWidth K M T w) : Defect K M T w := by
  intro P Q s edge
  have cut := OneSidedCutRank.cut (M.map (Int.castRingHom K)) P Q (atRows P s) (atCols Q s)
    Finset.inter_subset_left Finset.inter_subset_left
  have outsideRows : P \ atRows P s ⊆ Finset.univ \ rowSide s := by
    intro x hx
    obtain ⟨hp,ho⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hs ↦ ho (Finset.mem_inter.mpr ⟨hp,hs⟩)⟩
  have outsideCols : Q \ atCols Q s ⊆ Finset.univ \ colSide s := by
    intro y hy
    obtain ⟨hq,ho⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hs ↦ ho (Finset.mem_inter.mpr ⟨hq,hs⟩)⟩
  have pair := min_le_min (rank_mono (M.map (Int.castRingHom K))
    (show atRows P s ⊆ rowSide s from Finset.inter_subset_right) outsideCols)
    (rank_mono (M.map (Int.castRingHom K)) outsideRows (show atCols Q s ⊆ colSide s from Finset.inter_subset_right))
  exact cut.trans (Nat.add_le_add_left (pair.trans (low s edge)) _)

theorem protocol (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves = Finset.univ) (w b d : ℕ)
    (low : MinWidth K M T w) (cross : Cross M T b) (rank : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 4*d+max (w+2) b ∧ ∀ x y, p.eval x y = M x y :=
  CentroidProtocol.protocol K M binary T cover w b d (diagonal_defect K M T w low) cross rank

/-- A local numerical condition on the entries of the higher-rank crossing. -/
def Few (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (a : ℕ) : Prop :=
  (rows (sectionMatrix M P Q)).card ≤ 2^a ∨ (rows (sectionMatrix M P Q).transpose).card ≤ 2^a

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem few_works (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (a : ℕ) (few : Few M P Q a) : Works M P Q (a+1) := by
  rcases few with hr|hc
  · exact TwoMessageProtocol.few_rows _ (fun x y ↦ binary x.val y.val) _ hr
  · obtain ⟨pr,hp,ev⟩ := TwoMessageProtocol.few_rows (sectionMatrix M P Q).transpose
      (fun y x ↦ binary x.val y.val) _ hc
    exact ⟨ResidueProtocol.swap pr,by simpa only [ResidueProtocol.swap_cost] using hp,
      fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ev y x)⟩

theorem from_mixed (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves = Finset.univ) (w b d : ℕ)
    (test : ∀ s, T.EdgeCut s →
      (rk K M (rowSide s) (Finset.univ \ colSide s) ≤ w ∧ Works M (Finset.univ \ rowSide s) (colSide s) b) ∨
      (Works M (rowSide s) (Finset.univ \ colSide s) b ∧ rk K M (Finset.univ \ rowSide s) (colSide s) ≤ w))
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 4*d+max (w+2) b ∧ ∀ x y, p.eval x y = M x y := by
  let c := max (w+2) b
  have low : MinWidth K M T w := by
    intro s e
    rcases test s e with ⟨h,_⟩|⟨_,h⟩
    · exact (Nat.min_le_left ..).trans h
    · exact (Nat.min_le_right ..).trans h
  have upperLow (P : Finset X) (Q : Finset Y) (h : rk K M P Q ≤ w) : Works M P Q c :=
    cheap K M binary P Q _ (by dsimp [c]; omega)
  have done (P : Finset X) (Q : Finset Y) (h : Works M P Q b) : Works M P Q c :=
    restrict_works M h Finset.Subset.rfl Finset.Subset.rfl (Nat.le_max_right ..)
  have cross : Cross M T c := by
    intro s e
    rcases test s e with ⟨h,g⟩|⟨g,h⟩
    · exact ⟨upperLow _ _ h,done _ _ g⟩
    · exact ⟨done _ _ g,upperLow _ _ h⟩
  obtain ⟨p,hp,ev⟩ := protocol K M binary T cover w c d low cross rank
  exact ⟨p,by dsimp [c] at hp; omega,ev⟩

theorem from_profiles (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves = Finset.univ) (w a d : ℕ)
    (test : ∀ s, T.EdgeCut s →
      (rk K M (rowSide s) (Finset.univ \ colSide s) ≤ w ∧ Few M (Finset.univ \ rowSide s) (colSide s) a) ∨
      (Few M (rowSide s) (Finset.univ \ colSide s) a ∧ rk K M (Finset.univ \ rowSide s) (colSide s) ≤ w))
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 4*d+max (w+2) (a+1) ∧ ∀ x y, p.eval x y = M x y := by
  apply from_mixed K M binary T cover w (a+1) d _ rank
  intro s edge
  rcases test s edge with ⟨l,f⟩|⟨f,l⟩
  · exact Or.inl ⟨l,few_works M binary _ _ a f⟩
  · exact Or.inr ⟨few_works M binary _ _ a f,l⟩

end LogRank.OneSidedProtocol
