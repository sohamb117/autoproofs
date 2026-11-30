import proofs.LogRank.UnrestrictedRowBranch

/-! Field choices can range over arbitrary extensions and can be made
independently at each edge. Public initial messages may also choose the
appropriate player and a new row or column tree in every cell. -/

namespace LogRank.AdaptiveUnrestrictedBranch

open Matrix RankWidthTree SpanOverlapCut RankCutProtocol TwoMessageProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
variable {I : Type*} (F : I → Type*) [∀ i,Field (F i)]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def width (M : Matrix X Y ℤ) (T : RankWidthTree.Tree X) (w : ℕ) : Prop :=
  ∀ s,T.EdgeCut s → ∃ i, let R := M.map (Int.castRingHom (F i))
    rowRank R s+rowRank R (Finset.univ \ s) ≤ R.rank+w

theorem prime_width (M : Matrix X Y ℤ) (T : RankWidthTree.Tree X) (w : ℕ) (h : width F M T w) :
    UnrestrictedRowBranch.width M T w := by
  intro s edge
  obtain ⟨i,hi⟩ := h s edge
  let K := F i
  let A (P : Finset X) := sectionMatrix M P Finset.univ
  rcases CharP.char_is_prime_or_zero K (ringChar K) with prime|zero
  · let p : Nat.Primes := ⟨ringChar K,prime⟩
    letI : Fact p.val.Prime := ⟨p.property⟩
    have ranks (P : Finset X) : rowRank (M.map (Int.castRingHom (ZMod p.val))) P = rowRank (M.map (Int.castRingHom K)) P :=
      DenseCharacteristicTransfer.rank_eq_of_char (A P) (ZMod p.val) K p.val
    refine ⟨p,?_⟩
    dsimp only
    rw [ranks,ranks,DenseCharacteristicTransfer.rank_eq_of_char M (ZMod p.val) K p.val]
    exact hi
  · letI : CharZero K := (CharP.charP_zero_iff_charZero K).mp (ringChar.of_eq zero)
    obtain ⟨p,top⟩ := DenseCharacteristicTransfer.attaining_prime M K
    have le (P : Finset X) : rowRank (M.map (Int.castRingHom (ZMod p.val))) P ≤ rowRank (M.map (Int.castRingHom K)) P :=
      IntegerRankReduction.cast_rank_le (A P) (ZMod p.val) K
    refine ⟨p,?_⟩
    dsimp only
    rw [top]
    exact (Nat.add_le_add (le _) (le _)).trans hi

def tree (M : Matrix X Y ℤ) (w : ℕ) : Prop :=
  ∃ T : RankWidthTree.Tree X,T.leaves=Finset.univ ∧ width F M T w

theorem one_way (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w d : ℕ)
    (low : tree F M w) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 2*UnrestrictedRowBranch.steps d+2*w+2 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨T,cover,cert⟩ := low
  exact UnrestrictedRowBranch.protocol M binary T cover w d (prime_width F M T w cert) rank

/-- Each nonempty cell can use a width tree on a different side with any
number of certifying fields. -/
theorem protocol {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq Y]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (tag : X → A) (reply : A → Y → B)
    (a b w d : ℕ) (ca : Fintype.card A ≤ 2^a) (cb : Fintype.card B ≤ 2^b)
    (localTrees : ∀ i j, Nonempty (RowCell tag i) → Nonempty (ColCell reply i j) →
      tree F (cell M tag reply i j) w ∨ tree F (cell M tag reply i j).transpose w)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ a+b+(2*UnrestrictedRowBranch.steps d+2*w+2) ∧ ∀ x y,p.eval x y=M x y := by
  apply compose M tag reply a b _ ca cb
  intro i j rows cols
  let N := cell M tag reply i j
  have bin (x y) : N x y=0 ∨ N x y=1 := binary x.val y.val
  have dims : (N.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d :=
    (Nat.add_le_add_right (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val) 1).trans rank
  rcases localTrees i j rows cols with row|col
  · exact one_way F N bin w d row dims
  · have transposeDim : (N.transpose.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d := by
      change (N.map (Int.castRingHom ℝ)).transpose.rank+1 ≤ _
      simpa only [Matrix.rank_transpose] using dims
    obtain ⟨q,hq,ev⟩ := one_way F N.transpose (fun y x ↦ bin x y) w d col transposeDim
    exact ⟨ResidueProtocol.swap q,by simpa only [ResidueProtocol.swap_cost] using hq,
      fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ev y x)⟩

end LogRank.AdaptiveUnrestrictedBranch
