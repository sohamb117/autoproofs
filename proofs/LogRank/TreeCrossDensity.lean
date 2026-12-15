import proofs.LogRank.DensePrimeDescent
import proofs.LogRank.LocalVCProtocol

/-! Balancing the row labels makes one crossing occupy a constant fraction
of any input rectangle. Short protocols on both orientations thus suffice
without a separate span-intersection or cut-rank hypothesis. -/

namespace LogRank.TreeCrossDensity

open Matrix RankCutProtocol RankWidthTree RankWidthDrop CentroidProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A crossing of area at least one sixth remains cheap in every rectangle
with at least two row labels. -/
theorem cheap_rectangle (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y))
    (cover : ∀ x, Sum.inl x ∈ T.leaves) (b : ℕ) (cross : Cross M T b)
    (P : Finset X) (Q : Finset Y) (large : 2 ≤ P.card) :
    ∃ L ⊆ P, ∃ S ⊆ Q, P.card*Q.card ≤ 6*(L.card*S.card) ∧ Works M L S b := by
  let f : X ↪ X ⊕ Y := Function.Embedding.inl
  have cov : P.map f ⊆ T.leaves := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
    exact cover x
  obtain ⟨s,edge,lo,hi⟩ := balanced_edge_map T f P cov large
  let A := P ∩ rowSide s
  let B := Q ∩ colSide s
  have eqn : P.filter (fun x ↦ f x∈s) = A := by ext x; simp [A,f,rowSide]
  rw [eqn] at lo hi
  have left : A ⊆ P := Finset.inter_subset_left
  have top : B ⊆ Q := Finset.inter_subset_left
  have sum := Finset.card_sdiff_add_card_eq_card left
  have colsum := Finset.card_sdiff_add_card_eq_card top
  have rlo : P.card ≤ 3*(P \ A).card := by omega
  have area {l t : ℕ} (rows : P.card ≤ 3*l) (cols : Q.card ≤ 2*t) :
      P.card*Q.card ≤ 6*(l*t) := (Nat.mul_le_mul rows cols).trans_eq (by ring)
  rcases cross s edge with ⟨tr,bl⟩
  by_cases major : Q.card ≤ 2*B.card
  · refine ⟨P \ A,Finset.sdiff_subset,B,top,area rlo major,?_⟩
    apply restrict_works M bl _ (Finset.inter_subset_right) le_rfl
    intro x hx
    simp [A] at hx ⊢
    exact hx.2
  · refine ⟨A,left,Q \ B,Finset.sdiff_subset,area lo (by omega),?_⟩
    apply restrict_works M tr (Finset.inter_subset_right) _ le_rfl
    intro y hy
    simp [B] at hy ⊢
    exact hy.2

/-- Every large-rank restriction contains a dense real-rank-one corner. -/
theorem corners (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y))
    (cover : ∀ x, Sum.inl x ∈ T.leaves) (b : ℕ) (cross : Cross M T b) :
    DenseFieldCorners.Corners (fun _ : Unit ↦ ℝ) M (2^(b+3)) 2 1 := by
  intro P Q hard
  have lower := hard ()
  change 1<rk ℝ M P Q at lower
  have cap : rk ℝ M P Q ≤ P.card := (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe P)
  obtain ⟨L,l,S,s,space,work⟩ := cheap_rectangle M T cover b cross P Q (by omega)
  obtain ⟨U,u,V,v,den,one⟩ := DensePrimeDescent.terminal_corner M L S b work
  refine ⟨U,u.trans l,V,v.trans s,?_,(),?_⟩
  · calc _ ≤ 6*(2^b*(U.card*V.card)) := space.trans (Nat.mul_le_mul_left _ den)
         _ ≤ 8*(2^b*(U.card*V.card)) := Nat.mul_le_mul_right _ (by decide)
         _ = 2^(b+3)*(U.card*V.card) := by rw [pow_add]; ring
  · change 2*rk ℝ M U V ≤ (2-1)*rk ℝ M P Q
    omega

/-- Deterministic complexity from crossing costs alone. A VC bound on the
crossings is one way to certify those costs. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : ∀ x, Sum.inl x ∈ T.leaves) (b d : ℕ)
    (cross : Cross M T b) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 8*(b+d+4)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,h,ev⟩ := DenseFieldCorners.real_rank_protocol (fun _ : Unit ↦ ℝ) M binary
    (b+3) 2 1 d (by decide) rank (corners M T cover b cross)
  refine ⟨p,h.trans_eq ?_,ev⟩
  simp
  ring

theorem of_vc (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : ∀ x, Sum.inl x ∈ T.leaves) (v d : ℕ)
    (cross : ∀ s, T.EdgeCut s → LocalVCProtocol.eitherVC M (rowSide s) (Finset.univ \ colSide s) v ∧
      LocalVCProtocol.eitherVC M (Finset.univ \ rowSide s) (colSide s) v)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 8*(d*v+1+d+4)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  apply protocol M binary T cover (d*v+1) d _ rank
  intro s edge
  obtain ⟨left,right⟩ := cross s edge
  exact ⟨OneSidedProtocol.few_works M binary _ _ _ (LocalVCProtocol.few_of_vc M binary _ _ v d left rank),
    OneSidedProtocol.few_works M binary _ _ _ (LocalVCProtocol.few_of_vc M binary _ _ v d right rank)⟩

end LogRank.TreeCrossDensity
