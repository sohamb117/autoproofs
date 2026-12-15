import proofs.LogRank.OneSidedProtocol
import proofs.LogRank.SpanOverlapCut

/-! The available rank budget can be split among two dimensions. An edge
may use row-span separation or column-span separation over different fields.
The product of the two shifted dimensions controls the recursion. -/

namespace LogRank.SpanOverlapProtocol

open Matrix RankWidthDrop RankCutProtocol CentroidProtocol SpanOverlapCut UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Separated (Kr Kc : Type*) [Field Kr] [Field Kc] (M : Matrix X Y ℤ)
    (T : RankWidthTree.Tree (X ⊕ Y)) (u v : ℕ) : Prop :=
  let R := M.map (Int.castRingHom Kr)
  let C := M.map (Int.castRingHom Kc)
  ∀ s, T.EdgeCut s →
    rowRank R (rowSide s) + rowRank R (Finset.univ \ rowSide s) ≤ R.rank+u ∨
    colRank C (colSide s) + colRank C (Finset.univ \ colSide s) ≤ C.rank+v

private theorem paired_sum {l r p a b q : ℕ}
    (lp : l ≤ p) (rp : r ≤ p) (aq : a ≤ q) (bq : b ≤ q)
    (split : l+r ≤ p ∨ a+b ≤ q) : l*a+r*b ≤ p*q := by
  rcases split with row|col
  · calc l*a+r*b ≤ l*q+r*q := Nat.add_le_add (Nat.mul_le_mul_left l aq) (Nat.mul_le_mul_left r bq)
         _ = (l+r)*q := (Nat.add_mul ..).symm
         _ ≤ _ := Nat.mul_le_mul_right q row
  · calc l*a+r*b ≤ p*a+p*b := Nat.add_le_add (Nat.mul_le_mul_right a lp) (Nat.mul_le_mul_right b rp)
         _ = p*(a+b) := (Nat.mul_add ..).symm
         _ ≤ _ := Nat.mul_le_mul_left p col

/-- Both crossing ranks may be arbitrarily large. At every edge one
orientation of the global span partition needs a bounded intersection. -/
theorem protocol (Kr Kc : Type*) [Field Kr] [Field Kc] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (T : RankWidthTree.Tree (X ⊕ Y))
    (cover : T.leaves = Finset.univ) (u v b dr dc : ℕ) (separated : Separated Kr Kc M T u v)
    (cross : Cross M T b) (hr : (M.map (Int.castRingHom Kr)).rank ≤ u+2^dr)
    (hc : (M.map (Int.castRingHom Kc)).rank ≤ v+2^dc) :
    ∃ p : Protocol X Y, p.cost ≤ 4*(dr+dc)+max b (max (u+2) (v+2)) ∧ ∀ x y, p.eval x y=M x y := by
  let R := M.map (Int.castRingHom Kr)
  let C := M.map (Int.castRingHom Kc)
  let f (P : Finset X) := rowRank R P-u
  let g (Q : Finset Y) := colRank C Q-v
  let μ (P : Finset X) (Q : Finset Y) := f P*g Q
  let budget := max b (max (u+2) (v+2))
  have fm {L P : Finset X} (h : L ⊆ P) : f L ≤ f P := Nat.sub_le_sub_right
    (rank_mono R h (Finset.Subset.refl Finset.univ)) u
  have gm {S Q : Finset Y} (h : S ⊆ Q) : g S ≤ g Q := Nat.sub_le_sub_right
    (rank_mono C (Finset.Subset.refl Finset.univ) h) v
  have one (P : Finset X) (Q : Finset Y) (z : X ⊕ Y) : μ (atRows P {z}) (atCols Q {z})=0 := by
    rcases z with x|y
    · have e : atCols Q ({Sum.inl x} : Finset (X ⊕ Y)) = ∅ := by ext j; simp [atCols,colSide]
      rw [e]
      have cap := (sectionMatrix C Finset.univ (∅ : Finset Y)).rank_le_card_width
      change colRank C ∅ ≤ _ at cap
      have zero : colRank C ∅ = 0 := by simpa using cap
      simp [μ,g,zero]
    · have e : atRows P ({Sum.inr y} : Finset (X ⊕ Y)) = ∅ := by ext i; simp [atRows,rowSide]
      rw [e]
      have cap := (sectionMatrix R (∅ : Finset X) Finset.univ).rank_le_card_height
      change rowRank R ∅ ≤ _ at cap
      have zero : rowRank R ∅ = 0 := by simpa using cap
      simp [μ,f,zero]
  have balance (P : Finset X) (Q : Finset Y) (s : Finset (X ⊕ Y)) (edge : T.EdgeCut s) :
      μ (atRows P s) (atCols Q s) + μ (P \ atRows P s) (Q \ atCols Q s) ≤ μ P Q := by
    apply paired_sum (fm (show atRows P s ⊆ P from Finset.inter_subset_left)) (fm Finset.sdiff_subset)
      (gm (show atCols Q s ⊆ Q from Finset.inter_subset_left)) (gm Finset.sdiff_subset)
    rcases separated s edge with left|right
    · exact Or.inl (shifted_sum (rank_mono R Finset.inter_subset_left Finset.Subset.rfl)
        (rank_mono R Finset.sdiff_subset Finset.Subset.rfl) (SpanOverlapCut.rows R (rowSide s) u left P))
    · exact Or.inr (shifted_sum (rank_mono C Finset.Subset.rfl Finset.inter_subset_left)
        (rank_mono C Finset.Subset.rfl Finset.sdiff_subset) (SpanOverlapCut.cols C (colSide s) v right Q))
  have base (P : Finset X) (Q : Finset Y) (small : μ P Q ≤ 1) : Works M P Q budget := by
    by_cases left : f P ≤ 1
    · apply cheap Kr M binary P Q
      have le : rk Kr M P Q ≤ rowRank R P := rank_mono R Finset.Subset.rfl (Finset.subset_univ _)
      dsimp [f] at left
      dsimp [budget]; omega
    · have right : g Q ≤ 1 := by
        by_contra! both
        have low := Nat.mul_le_mul (show 2 ≤ f P by omega) (show 2 ≤ g Q by omega)
        change f P*g Q ≤ 1 at small
        omega
      apply cheap Kc M binary P Q
      have le : rk Kc M P Q ≤ colRank C Q := rank_mono C (Finset.subset_univ _) Finset.Subset.rfl
      dsimp [g] at right
      dsimp [budget]; omega
  have pr : 0 < (2:ℕ)^dr := by positivity
  have pc : 0 < (2:ℕ)^dc := by positivity
  have fm0 : f Finset.univ ≤ 2^dr := by
    have le : rowRank R Finset.univ ≤ R.rank := IntegerRankReduction.submatrix_le R Subtype.val Subtype.val
    change R.rank ≤ _ at hr
    dsimp [f]; omega
  have gm0 : g Finset.univ ≤ 2^dc := by
    have le : colRank C Finset.univ ≤ C.rank := IntegerRankReduction.submatrix_le C Subtype.val Subtype.val
    change C.rank ≤ _ at hc
    dsimp [g]; omega
  obtain ⟨p,hp,ev⟩ := by_measure M T cover μ budget (fun h1 h2 ↦ Nat.mul_le_mul (fm h1) (gm h2))
    (fun P Q z ↦ (one P Q z).le.trans (by decide)) balance base (cross_weaken M T cross (Nat.le_max_left ..)) (dr+dc) Finset.univ Finset.univ
    (by rw [pow_add]; exact Nat.mul_le_mul fm0 gm0)
  let x (a : X) : (Finset.univ : Finset X) := ⟨a,Finset.mem_univ _⟩
  let y (a : Y) : (Finset.univ : Finset Y) := ⟨a,Finset.mem_univ _⟩
  exact ⟨p.restrict x y,by simpa only [Protocol.cost_restrict] using hp,
    fun a c ↦ (Protocol.eval_restrict ..).trans (ev (x a) (y c))⟩

/-- A real-rank guarantee even when the two sets of dimensions are measured
in different characteristics. -/
theorem real_rank_protocol (Kr Kc : Type*) [Field Kr] [Field Kc] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (T : RankWidthTree.Tree (X ⊕ Y))
    (cover : T.leaves=Finset.univ) (w b d : ℕ) (sep : Separated Kr Kc M T w w) (cross : Cross M T b)
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 8*d+max (w+2) b ∧ ∀ x y, p.eval x y=M x y := by
  obtain ⟨p,hp,eqn⟩ := protocol Kr Kc M binary T cover w w b d d sep cross
    ((IntegerRankReduction.cast_rank_le M Kr ℝ).trans rank)
    ((IntegerRankReduction.cast_rank_le M Kc ℝ).trans rank)
  exact ⟨p,by omega,eqn⟩

end LogRank.SpanOverlapProtocol
