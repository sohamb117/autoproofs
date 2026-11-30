import proofs.LogRank.RankCentroid
import proofs.LogRank.RankWidthProtocol

/-! A centroid protocol with arbitrary high-rank crossing blocks. Recursion
depends only on the sum of the two diagonal ranks; crossing protocols run
once, after the first disagreement. -/

namespace LogRank.CentroidProtocol

open Matrix RankWidthTree RankWidthDrop RankCutProtocol RankCentroid UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def atRows (P : Finset X) (s : Finset (X ⊕ Y)) : Finset X := P ∩ rowSide s
def atCols (Q : Finset Y) (s : Finset (X ⊕ Y)) : Finset Y := Q ∩ colSide s

omit [Fintype Y] in
theorem rows_mono (P : Finset X) {s t : Finset (X ⊕ Y)} (st : s ⊆ t) : atRows P s ⊆ atRows P t := by
  intro x hx
  obtain ⟨hP,hs⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨hP,Finset.mem_filter.mpr ⟨Finset.mem_univ _,st (Finset.mem_filter.mp hs).2⟩⟩

omit [Fintype X] in
theorem cols_mono (Q : Finset Y) {s t : Finset (X ⊕ Y)} (st : s ⊆ t) : atCols Q s ⊆ atCols Q t := by
  intro y hy
  obtain ⟨hQ,hs⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_inter.mpr ⟨hQ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,st (Finset.mem_filter.mp hs).2⟩⟩

theorem rows_complement (P : Finset X) (s : Finset (X ⊕ Y)) :
    atRows P (Finset.univ \ s) = P \ atRows P s := by
  ext x
  simp [atRows,rowSide]

theorem cols_complement (Q : Finset Y) (s : Finset (X ⊕ Y)) :
    atCols Q (Finset.univ \ s) = Q \ atCols Q s := by
  ext y
  simp [atCols,colSide]

def Defect (K : Type*) [Field K] (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) (w : ℕ) : Prop :=
  ∀ P Q s, T.EdgeCut s →
    rk K M (atRows P s) (atCols Q s) + rk K M (P \ atRows P s) (Q \ atCols Q s) ≤ rk K M P Q+w

def Cross (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) (b : ℕ) : Prop :=
  ∀ s, T.EdgeCut s →
    Works M (rowSide s) (Finset.univ \ colSide s) b ∧ Works M (Finset.univ \ rowSide s) (colSide s) b

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem restrict_works (M : Matrix X Y ℤ) {P L : Finset X} {Q S : Finset Y} {b c : ℕ}
    (work : Works M P Q b) (rows : L ⊆ P) (cols : S ⊆ Q) (budget : b ≤ c) : Works M L S c := by
  obtain ⟨p,hp,ev⟩ := work
  let x (i : L) : P := ⟨i.val,rows i.property⟩
  let y (j : S) : Q := ⟨j.val,cols j.property⟩
  exact ⟨p.restrict x y,by simpa only [Protocol.cost_restrict] using hp.trans budget,
    fun i j ↦ (Protocol.eval_restrict ..).trans (ev (x i) (y j))⟩

private theorem three_way (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (A B : Finset (X ⊕ Y)) (c : ℕ)
    (child : ∀ i j, Works M (atRows P (part A B i)) (atCols Q (part A B j)) c) : Works M P Q (4+c) := by
  let tag (x : P) := classify A B (Sum.inl x.val)
  let reply (_ : Region) (y : Q) := classify A B (Sum.inr y.val)
  have hcount : Fintype.card Region ≤ 2^2 := by decide
  obtain ⟨p,hp,ev⟩ := TwoMessageProtocol.compose (sectionMatrix M P Q) tag reply 2 2 c hcount hcount
    (fun i j _ _ ↦ by
      obtain ⟨q,hq,eqn⟩ := child i j
      let row (x : TwoMessageProtocol.RowCell tag i) : atRows P (part A B i) :=
        ⟨x.val.val,Finset.mem_inter.mpr ⟨x.val.property,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_part A B (Sum.inl x.val.val) i).mp x.property⟩⟩⟩
      let col (y : TwoMessageProtocol.ColCell reply i j) : atCols Q (part A B j) :=
        ⟨y.val.val,Finset.mem_inter.mpr ⟨y.val.property,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_part A B (Sum.inr y.val.val) j).mp y.property⟩⟩⟩
      exact ⟨q.restrict row col,by simpa only [Protocol.cost_restrict] using hq,
        fun x y ↦ (Protocol.eval_restrict ..).trans (eqn (row x) (col y))⟩)
  exact ⟨p,hp,ev⟩

private theorem crossing (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) (b : ℕ) (hc : Cross M T b)
    (P : Finset X) (Q : Finset Y) {A B : Finset (X ⊕ Y)} (ea : T.EdgeCut A) (eb : T.EdgeCut B)
    (i j : Region) (ne : i ≠ j) : Works M (atRows P (part A B i)) (atCols Q (part A B j)) b := by
  obtain ⟨s,e,h|h⟩ := separated T A B ea eb i j ne
  · apply restrict_works M (hc s e).1 _ _ le_rfl
    · exact (rows_mono P h.1).trans Finset.inter_subset_right
    · intro y hy
      have hi := (Finset.mem_filter.mp (Finset.mem_inter.mp ((cols_mono Q h.2) hy)).2).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun z ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mp z).2⟩
  · apply restrict_works M (hc s e).2 _ _ le_rfl
    · intro x hx
      have hi := (Finset.mem_filter.mp (Finset.mem_inter.mp ((rows_mono P h.2) hx)).2).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun z ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mp z).2⟩
    · exact (cols_mono Q h.1).trans Finset.inter_subset_right

private theorem singleton_rank (K : Type*) [Field K] (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y)
    (z : X ⊕ Y) : rk K M (atRows P {z}) (atCols Q {z}) = 0 := by
  rcases z with x|y
  · have e : atCols Q ({Sum.inl x} : Finset (X ⊕ Y)) = ∅ := by ext j; simp [atCols,colSide]
    have cap := (sectionMatrix (M.map (Int.castRingHom K)) (atRows P ({Sum.inl x} : Finset (X ⊕ Y))) (atCols Q ({Sum.inl x} : Finset (X ⊕ Y)))).rank_le_card_width
    change rk K M _ _ ≤ _ at cap
    simpa only [Fintype.card_coe,e,Finset.card_empty,Nat.le_zero] using cap
  · have e : atRows P ({Sum.inr y} : Finset (X ⊕ Y)) = ∅ := by ext i; simp [atRows,rowSide]
    have cap := (sectionMatrix (M.map (Int.castRingHom K)) (atRows P ({Sum.inr y} : Finset (X ⊕ Y))) (atCols Q ({Sum.inr y} : Finset (X ⊕ Y)))).rank_le_card_height
    change rk K M _ _ ≤ _ at cap
    simpa only [Fintype.card_coe,e,Finset.card_empty,Nat.le_zero] using cap

/-- After resolving crossings, any monotone integer measure whose two
diagonal values sum to at most the parent can be halved at a ternary node. -/
theorem by_measure (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves = Finset.univ)
    (μ : Finset X → Finset Y → ℕ) (c : ℕ)
    (mono : ∀ {P L : Finset X} {Q S : Finset Y}, L ⊆ P → S ⊆ Q → μ L S ≤ μ P Q)
    (one : ∀ P Q (z : X ⊕ Y), μ (atRows P {z}) (atCols Q {z}) ≤ 1)
    (balance : ∀ P Q s, T.EdgeCut s → μ (atRows P s) (atCols Q s) + μ (P \ atRows P s) (Q \ atCols Q s) ≤ μ P Q)
    (base : ∀ P Q, μ P Q ≤ 1 → Works M P Q c)
    (cross : Cross M T c) (d : ℕ) :
    ∀ P Q, μ P Q ≤ 2^d → Works M P Q (4*d+c) := by
  induction d with
  | zero =>
    intro P Q h
    simpa using base P Q h
  | succ d ih =>
    intro P Q bound
    by_cases stop : μ P Q ≤ 1
    · exact restrict_works M (base P Q stop) Finset.Subset.rfl Finset.Subset.rfl (by omega)
    let weight (s : Finset (X ⊕ Y)) := μ (atRows P s) (atCols Q s)
    let heavy (s : Finset (X ⊕ Y)) := μ P Q < 2*weight s
    have full : weight Finset.univ = μ P Q := by simp [weight,atRows,atCols,rowSide,colSide]
    have ho : heavy Finset.univ := by change μ P Q < 2*weight Finset.univ; rw [full]; omega
    have up {s t : Finset (X ⊕ Y)} (h : s ⊆ t) (hs : heavy s) : heavy t :=
      hs.trans_le (Nat.mul_le_mul_left 2 (mono (rows_mono P h) (cols_mono Q h)))
    have single (z : X ⊕ Y) : ¬heavy {z} := by
      change ¬ μ P Q < 2*μ _ _
      have small := one P Q z
      omega
    have noempty : ¬heavy ∅ := by
      let z : X ⊕ Y := T.rec (fun x ↦ x) (fun _ _ left _ ↦ left)
      exact fun h ↦ single z (up (Finset.empty_subset _) h)
    have opposite (s) (e : T.EdgeCut s) (hi : heavy s) : ¬heavy (Finset.univ \ s) := by
      have cut := balance P Q s e
      dsimp [heavy,weight] at hi ⊢
      rw [rows_complement,cols_complement]
      omega
    obtain ⟨A,B,ea,eb,nonheavy⟩ := centroid T cover heavy (fun h hf ↦ up h hf) ho single noempty opposite
    have answer : Works M P Q (4+(4*d+c)) := by
      apply three_way M P Q A B
      intro i j
      by_cases same : i=j
      · subst j
        have h := nonheavy i
        dsimp [heavy,weight] at h
        rw [pow_succ] at bound
        exact ih _ _ (by omega)
      · exact restrict_works M (crossing M T c cross P Q ea eb i j same) Finset.Subset.rfl Finset.Subset.rfl (by omega)
    convert answer using 1; omega

/-- Truncation turns an additive overlap allowance into an exact bound on
the sum of the shifted child sizes. -/
theorem shifted_sum {l r p w : ℕ} (hl : l ≤ p) (hr : r ≤ p) (sum : l+r ≤ p+w) :
    (l-w)+(r-w) ≤ p-w := by omega

theorem cross_weaken (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) {b c : ℕ}
    (h : Cross M T b) (le : b ≤ c) : Cross M T c := by
  intro s e
  exact ⟨restrict_works M (h s e).1 Finset.Subset.rfl Finset.Subset.rfl le,
    restrict_works M (h s e).2 Finset.Subset.rfl Finset.Subset.rfl le⟩

/-- Four membership bits halve the excess rank above w on continuing
branches. A crossing protocol runs once, on termination. -/
theorem recursive (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves = Finset.univ) (w b : ℕ)
    (hd : Defect K M T w) (hc : Cross M T b) (d : ℕ) :
    ∀ P Q, rk K M P Q ≤ w+2^d → Works M P Q (4*d+max (w+2) b) := by
  let μ (P : Finset X) (Q : Finset Y) := rk K M P Q-w
  have positive : 0 < (2:ℕ)^d := by positivity
  apply fun P Q h ↦ by_measure M T cover μ (max (w+2) b) ?_ ?_ ?_ ?_
    (cross_weaken M T hc (Nat.le_max_right ..)) d P Q (by dsimp [μ]; omega)
  · intro P L Q S hL hS
    exact Nat.sub_le_sub_right (rank_mono _ hL hS) w
  · intro P Q z
    simp [μ,singleton_rank]
  · intro P Q s edge
    exact shifted_sum (rank_mono _ Finset.inter_subset_left Finset.inter_subset_left)
      (rank_mono _ Finset.sdiff_subset Finset.sdiff_subset) (hd P Q s edge)
  · intro P Q h
    exact cheap K M binary P Q _ (by dsimp [μ] at h; omega)

theorem protocol (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves = Finset.univ) (w b d : ℕ)
    (hd : Defect K M T w) (hc : Cross M T b)
    (hr : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 4*d+max (w+2) b ∧ ∀ x y, p.eval x y = M x y := by
  have rank : rk K M Finset.univ Finset.univ ≤ w+2^d :=
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom K)) Subtype.val Subtype.val).trans
      ((IntegerRankReduction.cast_rank_le M K ℝ).trans hr)
  obtain ⟨p,hp,ev⟩ := recursive K M binary T cover w b hd hc d Finset.univ Finset.univ rank
  let x (v : X) : (Finset.univ : Finset X) := ⟨v,Finset.mem_univ _⟩
  let y (v : Y) : (Finset.univ : Finset Y) := ⟨v,Finset.mem_univ _⟩
  exact ⟨p.restrict x y,by simpa only [Protocol.cost_restrict] using hp,
    fun a c ↦ (Protocol.eval_restrict ..).trans (ev (x a) (y c))⟩

end LogRank.CentroidProtocol
