import proofs.LogRank.RankWidthDrop
import proofs.LogRank.ProtocolRectangle

/-! Log-rank for matrices with logarithmic crossing rank in a vertex
decomposition. The tree and field may vary between transcript rectangles. -/

namespace LogRank.RankWidthProtocol

open Matrix RankWidthTree RankWidthDrop RankCutProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem has_cuts (K : Type*) [Field K] (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y))
    (cover : ∀ x, Sum.inl x ∈ T.leaves) (w : ℕ) (width : Width (M.map (Int.castRingHom K)) T w) :
    HasCuts K M w := by
  intro P Q high
  obtain ⟨L,_,S,_,cross1,cross2,diag1,diag2⟩ := cut_on_restriction (M.map (Int.castRingHom K)) T
    cover w width P Q (by change 3*w+1 < blockRank _ P Q at high; omega)
  refine ⟨L,S,?_⟩
  intro i j
  cases i <;> cases j
  · exact diag2
  · change 3*blockRank _ (P \ L) S ≤ 2*blockRank _ P Q+3*w
    omega
  · change 3*blockRank _ L (Q \ S) ≤ 2*blockRank _ P Q+3*w
    omega
  · exact diag1

/-- Width may be measured over any field, and the budget is measured in
terms of the real rank of the original 0–1 matrix. -/
theorem protocol (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : ∀ x, Sum.inl x ∈ T.leaves) (w d : ℕ)
    (width : Width (M.map (Int.castRingHom K)) T w) (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 3*w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 4*d+3*w+2 ∧ ∀ x y, p.eval x y = M x y :=
  RankCutProtocol.protocol K M binary w d (has_cuts K M T cover w width)
    ((IntegerRankReduction.cast_rank_le M K ℝ).trans rank)

/-- The same size bound holds inside every chosen restriction, with the
exponent measured against the real rank of that restriction. -/
theorem monochromatic (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : ∀ x, Sum.inl x ∈ T.leaves) (w d : ℕ)
    (width : Width (M.map (Int.castRingHom K)) T w) (P : Finset X) (Q : Finset Y)
    (rank : rk ℝ M P Q ≤ 3*w+2^d) :
    ∃ L ⊆ P, ∃ S ⊆ Q, ∃ c : ℤ, (∀ x ∈ L, ∀ y ∈ S, M x y=c) ∧
      P.card*Q.card ≤ 2^(4*d+3*w+2)*(L.card*S.card) := by
  classical
  have r : rk K M P Q ≤ rk ℝ M P Q := IntegerRankReduction.cast_rank_le (sectionMatrix M P Q) K ℝ
  obtain ⟨pr,depth,correct⟩ := recursive_protocol K M binary w (has_cuts K M T cover w width) d P Q (r.trans rank)
  obtain ⟨L,_,S,_,c,ev,size⟩ := pr.rectangle Finset.univ Finset.univ
  let eP : P ↪ X := Function.Embedding.subtype _
  let eQ : Q ↪ Y := Function.Embedding.subtype _
  refine ⟨L.map eP,?_,S.map eQ,?_,c,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
    exact v.property
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    exact v.property
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
    exact (correct v u).symm.trans (ev v hv u hu)
  · simp only [Finset.card_univ,Fintype.card_coe] at size
    rw [Finset.card_map,Finset.card_map]
    exact size.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) depth))

/-- An explicit form of the logarithmic communication bound. -/
theorem protocol_log (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : ∀ x, Sum.inl x ∈ T.leaves) (w : ℕ)
    (width : Width (M.map (Int.castRingHom K)) T w) :
    let r := (M.map (Int.castRingHom ℝ)).rank
    ∃ p : Protocol X Y, p.cost ≤ 3*w+4*(r+1).log2+6 ∧ ∀ x y, p.eval x y = M x y := by
  let r := (M.map (Int.castRingHom ℝ)).rank
  have pow : r+1 < 2^((r+1).log2+1) := Nat.lt_log2_self
  obtain ⟨p,hp,ev⟩ := protocol K M binary T cover w ((r+1).log2+1) width (by change r ≤ _; omega)
  exact ⟨p,by change p.cost ≤ 3*w+4*(r+1).log2+6; omega,ev⟩

/-- Every current rectangle contains a monochromatic subrectangle of
relative area at least 1/(64 · 2^(3w) · (r+1)^4), using its own real rank. -/
theorem polynomial_rectangle (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : ∀ x, Sum.inl x ∈ T.leaves) (w : ℕ)
    (width : Width (M.map (Int.castRingHom K)) T w) (P : Finset X) (Q : Finset Y) :
    let r := rk ℝ M P Q
    ∃ L ⊆ P, ∃ S ⊆ Q, ∃ c : ℤ, (∀ x ∈ L, ∀ y ∈ S, M x y=c) ∧
      P.card*Q.card ≤ (64*2^(3*w)*(r+1)^4)*(L.card*S.card) := by
  let r := rk ℝ M P Q
  let d := (r+1).log2+1
  have pow : r+1 < 2^d := Nat.lt_log2_self
  obtain ⟨L,hL,S,hS,c,mono,area⟩ := monochromatic K M binary T cover w d width P Q
    (by change r ≤ _; omega)
  have upper : 2^d ≤ (r+1)*2 := by
    unfold d
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.log2_self_le (by omega))
  have fac : 2^(4*d+3*w+2) ≤ 64*2^(3*w)*(r+1)^4 := by
    calc 2^(4*d+3*w+2) = 4*2^(3*w)*(2^d)^4 := by
           rw [pow_add, pow_add, Nat.mul_comm 4 d, pow_mul]; ring
         _ ≤ 4*2^(3*w)*((r+1)*2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 4)
         _ = _ := by ring
  exact ⟨L,hL,S,hS,c,mono,area.trans (Nat.mul_le_mul_right _ fac)⟩

/-- Two preliminary messages may select a separate decomposition in every
output rectangle. The communication bound only pays the message lengths. -/
theorem after_messages {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (tag : X → I) (reply : I → Y → J) (a b w d : ℕ)
    (first : Fintype.card I ≤ 2^a) (second : Fintype.card J ≤ 2^b)
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 3*w+2^d)
    (localTrees : ∀ i j, Nonempty (TwoMessageProtocol.RowCell tag i) → Nonempty (TwoMessageProtocol.ColCell reply i j) →
      ∃ T : RankWidthTree.Tree (TwoMessageProtocol.RowCell tag i ⊕ TwoMessageProtocol.ColCell reply i j),
        (∀ x, Sum.inl x ∈ T.leaves) ∧ Width ((TwoMessageProtocol.cell M tag reply i j).map (Int.castRingHom K)) T w) :
    ∃ p : Protocol X Y, p.cost ≤ a+b+(4*d+3*w+2) ∧ ∀ x y, p.eval x y=M x y := by
  apply TwoMessageProtocol.compose M tag reply a b (4*d+3*w+2) first second
  intro i j usedX usedY
  obtain ⟨T,cover,width⟩ := localTrees i j usedX usedY
  exact protocol K _ (fun x y ↦ binary x.val y.val) T cover w d width
    ((IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ))
      (Subtype.val : TwoMessageProtocol.RowCell tag i → X) (Subtype.val : TwoMessageProtocol.ColCell reply i j → Y)).trans rank)

end LogRank.RankWidthProtocol
