import proofs.LogRank.SpanOverlapProtocol

/-! Different tree edges may use different characteristics and different
input sides. Only one dimension needs to split at any given edge. -/

namespace LogRank.FieldChoiceProtocol

open Matrix RankWidthDrop RankCutProtocol CentroidProtocol SpanOverlapCut UniversalCompletion

private theorem product_split {I : Type*} [Fintype I] (l r p : I → ℕ)
    (lp : ∀ i, l i ≤ p i) (rp : ∀ i, r i ≤ p i) (i : I) (good : l i+r i ≤ p i) :
    (∏ j, l j)+(∏ j, r j) ≤ ∏ j, p j := by
  classical
  let S := Finset.univ.erase i
  have separate (f : I → ℕ) : (∏ j, f j) = f i * ∏ j ∈ S, f j :=
    (Finset.mul_prod_erase _ f (Finset.mem_univ i)).symm
  rw [separate l,separate r,separate p]
  have ll : (∏ j ∈ S, l j) ≤ ∏ j ∈ S, p j := Finset.prod_le_prod' (fun j _ ↦ lp j)
  have rr : (∏ j ∈ S, r j) ≤ ∏ j ∈ S, p j := Finset.prod_le_prod' (fun j _ ↦ rp j)
  calc _ ≤ l i*(∏ j ∈ S,p j)+r i*(∏ j ∈ S,p j) := Nat.add_le_add (Nat.mul_le_mul_left _ ll) (Nat.mul_le_mul_left _ rr)
       _ = (l i+r i)*(∏ j ∈ S,p j) := (Nat.add_mul ..).symm
       _ ≤ _ := Nat.mul_le_mul_right _ good

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

noncomputable def rankChoice (K : Type*) [Field K] (onRows : Bool) (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) : ℕ :=
  if onRows then rowRank (M.map (Int.castRingHom K)) P else colRank (M.map (Int.castRingHom K)) Q

def splits (K : Type*) [Field K] (onRows : Bool) (M : Matrix X Y ℤ) (s : Finset (X ⊕ Y)) (w : ℕ) : Prop :=
  let A := M.map (Int.castRingHom K)
  if onRows then rowRank A (rowSide s)+rowRank A (Finset.univ \ rowSide s) ≤ A.rank+w
  else colRank A (colSide s)+colRank A (Finset.univ \ colSide s) ≤ A.rank+w

omit [DecidableEq X] [DecidableEq Y] in
private theorem choice_mono (K : Type*) [Field K] (onRows : Bool) (M : Matrix X Y ℤ) {L P : Finset X} {S Q : Finset Y}
    (hL : L ⊆ P) (hS : S ⊆ Q) : rankChoice K onRows M L S ≤ rankChoice K onRows M P Q := by
  cases onRows
  · exact rank_mono _ Finset.Subset.rfl hS
  · exact rank_mono _ hL Finset.Subset.rfl

private theorem one_choice (K : Type*) [Field K] (onRows : Bool) (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y)
    (z : X ⊕ Y) : rankChoice K onRows M (atRows P {z}) (atCols Q {z}) ≤ 1 := by
  have rx : (atRows P {z}).card ≤ 1 := by
    rcases z with x|y
    · apply (Finset.card_le_card (t := {x}) _).trans (by simp)
      intro i hi
      simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    · simp [atRows,rowSide]
  have cy : (atCols Q {z}).card ≤ 1 := by
    rcases z with x|y
    · simp [atCols,colSide]
    · apply (Finset.card_le_card (t := {y}) _).trans (by simp)
      intro i hi
      simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  cases onRows
  · exact (Matrix.rank_le_card_width _).trans (by simpa only [Fintype.card_coe] using cy)
  · exact (Matrix.rank_le_card_height _).trans (by simpa only [Fintype.card_coe] using rx)

omit [DecidableEq X] [DecidableEq Y] in
private theorem choice_bounds (K : Type*) [Field K] (onRows : Bool) (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) :
    rk K M P Q ≤ rankChoice K onRows M P Q ∧ rankChoice K onRows M P Q ≤ (M.map (Int.castRingHom K)).rank := by
  cases onRows
  · exact ⟨rank_mono _ (Finset.subset_univ _) Finset.Subset.rfl,IntegerRankReduction.submatrix_le _ Subtype.val Subtype.val⟩
  · exact ⟨rank_mono _ Finset.Subset.rfl (Finset.subset_univ _),IntegerRankReduction.submatrix_le _ Subtype.val Subtype.val⟩

private theorem choice_split (K : Type*) [Field K] (onRows : Bool) (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y)
    (s : Finset (X ⊕ Y)) (w : ℕ) (ok : splits K onRows M s w) :
    rankChoice K onRows M (atRows P s) (atCols Q s) + rankChoice K onRows M (P \ atRows P s) (Q \ atCols Q s)
      ≤ rankChoice K onRows M P Q + w := by
  cases onRows
  · exact SpanOverlapCut.cols _ _ _ ok Q
  · exact SpanOverlapCut.rows _ _ _ ok P

/-- A finite list of field/side choices may be shared across the entire
tree. Its bit cost is the sum of the chosen rank exponents, regardless of
the number of different edges using each choice. -/
theorem protocol {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]
    (onRows : I → Bool) (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves=Finset.univ) (w b : ℕ) (d : I → ℕ)
    (at_edge : ∀ s, T.EdgeCut s → ∃ i, splits (F i) (onRows i) M s w)
    (cross : Cross M T b) (dimensions : ∀ i, (M.map (Int.castRingHom (F i))).rank ≤ w+2^(d i)) :
    ∃ p : Protocol X Y, p.cost ≤ 4*(∑ i,d i)+max (w+2) b ∧ ∀ x y, p.eval x y=M x y := by
  classical
  let f (P : Finset X) (Q : Finset Y) (i : I) := rankChoice (F i) (onRows i) M P Q-w
  let μ (P : Finset X) (Q : Finset Y) := ∏ i, f P Q i
  have fm {L P : Finset X} {S Q : Finset Y} (hL : L ⊆ P) (hS : S ⊆ Q) (i : I) : f L S i ≤ f P Q i :=
    Nat.sub_le_sub_right (choice_mono (F i) _ M hL hS) w
  have one (P : Finset X) (Q : Finset Y) (z : X ⊕ Y) : μ (atRows P {z}) (atCols Q {z}) ≤ 1 := by
    have le := Finset.prod_le_prod' (s:=Finset.univ) (fun i _ ↦ (Nat.sub_le _ w).trans (one_choice (F i) (onRows i) M P Q z))
    simpa only [μ,f,Finset.prod_const_one] using le
  have balance (P : Finset X) (Q : Finset Y) (s : Finset (X ⊕ Y)) (edge : T.EdgeCut s) :
      μ (atRows P s) (atCols Q s)+μ (P \ atRows P s) (Q \ atCols Q s) ≤ μ P Q := by
    obtain ⟨i,ok⟩ := at_edge s edge
    apply product_split _ _ _ (fm Finset.inter_subset_left Finset.inter_subset_left)
      (fm Finset.sdiff_subset Finset.sdiff_subset) i
    apply shifted_sum (choice_mono (F i) (onRows i) M Finset.inter_subset_left Finset.inter_subset_left)
      (choice_mono (F i) (onRows i) M Finset.sdiff_subset Finset.sdiff_subset)
    exact choice_split (F i) (onRows i) M P Q s w ok
  have base (P : Finset X) (Q : Finset Y) (small : μ P Q ≤ 1) : Works M P Q (max (w+2) b) := by
    have ex : ∃ i, f P Q i ≤ 1 := by
      by_contra! many
      have le : (∏ _ : I, (2:ℕ)) ≤ μ P Q := Finset.prod_le_prod' (fun i _ ↦ many i)
      have gt := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ Fintype.card I from Fintype.card_pos)
      simp only [Finset.prod_const,Finset.card_univ] at le
      omega
    obtain ⟨i,hi⟩ := ex
    have rank := (choice_bounds (F i) (onRows i) M P Q).1
    dsimp [f] at hi
    exact cheap (F i) M binary P Q _ (by omega)
  have full : μ Finset.univ Finset.univ ≤ 2^(∑ i,d i) := by
    have le (i : I) : f Finset.univ Finset.univ i ≤ 2^(d i) := by
      have pos : 0 < (2:ℕ)^(d i) := by positivity
      have e := ((choice_bounds (F i) (onRows i) M Finset.univ Finset.univ).2).trans (dimensions i)
      dsimp [f]; omega
    apply (Finset.prod_le_prod' (s:=Finset.univ) (fun i _ ↦ le i)).trans_eq
    exact (Finset.prod_pow_eq_pow_sum _ _ _)
  obtain ⟨p,hp,ev⟩ := by_measure M T cover μ (max (w+2) b)
    (fun hL hS ↦ Finset.prod_le_prod' (fun i _ ↦ fm hL hS i)) one balance base
    (cross_weaken M T cross (Nat.le_max_right ..)) (∑ i,d i) Finset.univ Finset.univ full
  let x (a : X) : (Finset.univ : Finset X) := ⟨a,Finset.mem_univ _⟩
  let y (a : Y) : (Finset.univ : Finset Y) := ⟨a,Finset.mem_univ _⟩
  exact ⟨p.restrict x y,by simpa only [Protocol.cost_restrict] using hp,
    fun a c ↦ (Protocol.eval_restrict ..).trans (ev (x a) (y c))⟩

end LogRank.FieldChoiceProtocol
