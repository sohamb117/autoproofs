import proofs.LogRank.FieldChoiceProtocol

/-! A row-only branch decomposition with small span intersections bounds the
number of different rows, without conditions on any crossing submatrix. -/

namespace LogRank.RowBranchProtocol

open Matrix RankWidthTree RankCentroid RankWidthDrop RankCutProtocol
open SpanOverlapCut XorCoverProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

def slots (n : ℕ) : ℕ := if n=0 then 1 else 2*n-1

private theorem slots_sum (p l r o : ℕ) (large : 1<p) (mass : l+r+o ≤ p)
    (left : 2*l ≤ p) (right : 2*r ≤ p) (outside : 2*o ≤ p) :
    slots l+slots r+slots o ≤ slots p := by
  unfold slots
  split_ifs <;> omega

/-- A ternary centroid partitions a row set into low-measure terminal sets.
The number of terminal sets is linear in the initial measure. -/
theorem count_by_measure {A : Type*} [DecidableEq A] (label : X → A)
    (T : RankWidthTree.Tree X) (cover : T.leaves = Finset.univ) (μ : Finset X → ℕ)
    (mono : ∀ {P S}, S ⊆ P → μ S ≤ μ P) (single : ∀ x, μ {x} ≤ 1) (null : μ ∅=0)
    (balance : ∀ P s, T.EdgeCut s → μ (P ∩ s) + μ (P \ (P ∩ s)) ≤ μ P)
    (b : ℕ) (base : ∀ P, μ P ≤ 1 → (P.image label).card ≤ b) (d : ℕ) :
    ∀ P, μ P ≤ 2^d → (P.image label).card ≤ slots (μ P)*b := by
  induction d with
  | zero =>
    intro P h
    have e : slots (μ P)=1 := by simp only [slots]; split_ifs <;> omega
    simpa only [e,one_mul] using base P h
  | succ d ih =>
    intro P bound
    by_cases stop : μ P ≤ 1
    · have e : slots (μ P)=1 := by simp only [slots]; split_ifs <;> omega
      simpa only [e,one_mul] using base P stop
    let heavy (s : Finset X) := μ P < 2*μ (P ∩ s)
    have full : heavy Finset.univ := by simpa [heavy] using (show μ P < 2*μ P by omega)
    have up {s t : Finset X} (st : s ⊆ t) (hs : heavy s) : heavy t :=
      hs.trans_le (Nat.mul_le_mul_left 2 (mono (Finset.inter_subset_inter_left st)))
    have one (x : X) : ¬heavy {x} := by
      have le := (mono (Finset.inter_subset_right : P ∩ {x} ⊆ {x})).trans (single x)
      dsimp [heavy]; omega
    let x₀ : X := T.rec (fun x ↦ x) (fun _ _ left _ ↦ left)
    have empty : ¬heavy ∅ := fun h ↦ one x₀ (up (Finset.empty_subset _) h)
    have opposite (s : Finset X) (edge : T.EdgeCut s) (h : heavy s) : ¬heavy (Finset.univ \ s) := by
      have eqn : P ∩ (Finset.univ \ s) = P \ (P ∩ s) := by ext x; simp
      have le := balance P s edge
      dsimp [heavy] at h ⊢
      rw [eqn]; omega
    obtain ⟨A,B,eA,_,loc,light⟩ := centroid_with_union T cover heavy (fun h hs ↦ up h hs) full one empty opposite
    let C (i : Region) := (P ∩ part A B i).image label
    let q (i : Region) := μ (P ∩ part A B i)
    have size (i : Region) : (C i).card ≤ slots (q i)*b := by
      have lo := light i
      dsimp [heavy] at lo
      rw [pow_succ] at bound
      exact ih _ (by omega)
    have included : P.image label ⊆ (C .left ∪ C .right) ∪ C .outside := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have mem : label x ∈ C (classify A B x) := Finset.mem_image.mpr
        ⟨x,Finset.mem_inter.mpr ⟨hx,(mem_part ..).mp rfl⟩,rfl⟩
      cases eqn : classify A B x <;> simp only [eqn] at mem <;> simp [mem]
    have p1 := Finset.card_le_card included
    have p2 := Finset.card_union_le (C .left ∪ C .right) (C .outside)
    have p3 := Finset.card_union_le (C .left) (C .right)
    have l := size .left
    have r := size .right
    have o := size .outside
    let U := P ∩ (A ∪ B)
    have ul : U ∩ A = P ∩ part A B .left := by ext x; simp [U,part]
    have ur : U \ (U ∩ A) = P ∩ part A B .right := by ext x; simp [U,part]; tauto
    have out : P \ U = P ∩ part A B .outside := by ext x; simp [U,part]
    have inner := balance U A eA
    rw [ur,ul] at inner
    have outer : μ U + μ (P ∩ part A B .outside) ≤ μ P := by
      rw [← out]
      rcases loc with root|edge
      · simp [U,root,cover,null]
      · exact balance P _ edge
    have mass : q .left + q .right + q .outside ≤ μ P := by dsimp [q]; omega
    have half (i : Region) : 2*q i ≤ μ P := Nat.le_of_not_gt (light i)
    have total := Nat.mul_le_mul_right b (slots_sum _ _ _ _ (by omega) mass (half _) (half _) (half _))
    rw [Nat.add_mul,Nat.add_mul] at total
    omega

omit [Fintype X] [DecidableEq X] in
/-- The binary profiles on a set of rows have cardinality bounded by two
to the rank of the full-column restriction, over any field. -/
theorem count_rank (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (P : Finset X) : (P.image (rowBits M)).card ≤ 2^rowRank (M.map (Int.castRingHom K)) P := by
  classical
  let S := P.image (rowBits M)
  let pick (s : S) : X := (Finset.mem_image.mp s.property).choose
  have picked (s : S) : pick s ∈ P ∧ rowBits M (pick s)=s.val := (Finset.mem_image.mp s.property).choose_spec
  let R := M.map (Int.castRingHom K)
  let A := R.submatrix pick id
  have inject : Function.Injective A.row := by
    intro p q h
    apply Subtype.ext
    rw [← (picked p).2,← (picked q).2]
    funext y
    have t := congrFun h y
    change (M (pick p) y : K) = (M (pick q) y : K) at t
    rcases binary (pick p) y with h₁|h₁ <;> rcases binary (pick q) y with h₂|h₂ <;> simp_all [rowBits]
  have card := ProfileProtocol.card_rows (A:=A) (fun x y ↦ by
    change (M (pick x) y : K)=0 ∨ (M (pick x) y : K)=1
    rcases binary (pick x) y with h|h <;> simp [h]) inject
  let f (s : S) : P := ⟨pick s,(picked s).1⟩
  let g (y : Y) : (Finset.univ : Finset Y) := ⟨y,Finset.mem_univ _⟩
  have le : A.rank ≤ rowRank R P := IntegerRankReduction.submatrix_le (sectionMatrix R P Finset.univ) f g
  exact (by simpa only [Fintype.card_coe] using card : (P.image (rowBits M)).card ≤ 2^A.rank).trans
    (Nat.pow_le_pow_right (by decide) le)

/-- Every edge may choose a field from a fixed finite list. Only the
row-side matroid is tested; the columns are unrestricted. -/
theorem profiles_exact {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]
    (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w : ℕ)
    (overlap : ∀ s, T.EdgeCut s → ∃ i, let R := M.map (Int.castRingHom (F i))
      rowRank R s + rowRank R (Finset.univ \ s) ≤ R.rank+w)
    :
    (rows M).card ≤ slots (∏ i, ((M.map (Int.castRingHom (F i))).rank-w)) * 2^(w+1) := by
  classical
  let R (i : I) := M.map (Int.castRingHom (F i))
  let f (P : Finset X) (i : I) := rowRank (R i) P-w
  let μ (P : Finset X) := ∏ i, f P i
  have fm {S P : Finset X} (h : S ⊆ P) (i : I) : f S i ≤ f P i :=
    Nat.sub_le_sub_right (rank_mono _ h Finset.Subset.rfl) w
  have one (x : X) : μ {x} ≤ 1 := by
    have small (i : I) : f {x} i ≤ 1 := (Nat.sub_le ..).trans
      ((Matrix.rank_le_card_height (sectionMatrix (R i) {x} Finset.univ)).trans (by simp))
    simpa only [μ,Finset.prod_const_one] using Finset.prod_le_prod' (s:=Finset.univ) (fun i _ ↦ small i)
  have split (P s : Finset X) (edge : T.EdgeCut s) : μ (P ∩ s)+μ (P \ (P ∩ s)) ≤ μ P := by
    obtain ⟨i,good⟩ := overlap s edge
    apply FieldChoiceProtocol.product_split _ _ _ (fm Finset.inter_subset_left) (fm Finset.sdiff_subset) i
    apply CentroidProtocol.shifted_sum (rank_mono _ Finset.inter_subset_left Finset.Subset.rfl)
      (rank_mono _ Finset.sdiff_subset Finset.Subset.rfl)
    exact SpanOverlapCut.rows (R i) s w good P
  have base (P : Finset X) (small : μ P ≤ 1) : (P.image (rowBits M)).card ≤ 2^(w+1) := by
    have ex : ∃ i, f P i ≤ 1 := by
      by_contra! many
      have le : (∏ _ : I, (2:ℕ)) ≤ μ P := Finset.prod_le_prod' (fun i _ ↦ many i)
      have gt := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ Fintype.card I from Fintype.card_pos)
      simp only [Finset.prod_const,Finset.card_univ] at le
      omega
    obtain ⟨i,lo⟩ := ex
    change rowRank (M.map (Int.castRingHom (F i))) P - w ≤ 1 at lo
    exact (count_rank (F i) M binary P).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have zero (i : I) : f ∅ i=0 := by
    have le := Matrix.rank_le_card_height (sectionMatrix (R i) (∅ : Finset X) Finset.univ)
    have : rowRank (R i) ∅=0 := Nat.eq_zero_of_le_zero (by simpa only [Fintype.card_coe,Finset.card_empty] using le)
    simp [f,this]
  have null : μ ∅=0 := by simp [μ,zero]
  have count := count_by_measure (rowBits M) T cover μ (fun sub ↦ Finset.prod_le_prod' (fun i _ ↦ fm sub i))
    one null split (2^(w+1)) base _ Finset.univ Nat.lt_two_pow_self.le
  have eqn : rows M = Finset.univ.image (rowBits M) := by ext z; simp [mem_rows]
  rw [eqn]
  have bound : μ Finset.univ ≤ ∏ i, ((R i).rank-w) := Finset.prod_le_prod' (fun i _ ↦
    Nat.sub_le_sub_right (IntegerRankReduction.submatrix_le (R i) Subtype.val Subtype.val) w)
  apply count.trans (Nat.mul_le_mul_right _ _)
  change slots (μ Finset.univ) ≤ slots (∏ i, ((R i).rank-w))
  unfold slots
  split_ifs <;> omega

/-- A power-of-two bound for communicating the resulting profile. -/
theorem profiles {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]
    (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w : ℕ) (d : I → ℕ)
    (overlap : ∀ s, T.EdgeCut s → ∃ i, let R := M.map (Int.castRingHom (F i))
      rowRank R s + rowRank R (Finset.univ \ s) ≤ R.rank+w)
    (dimensions : ∀ i, (M.map (Int.castRingHom (F i))).rank ≤ w+2^(d i)) :
    (rows M).card ≤ 2^((∑ i,d i)+w+2) := by
  have count := profiles_exact F M binary T cover w overlap
  let e := ∑ i,d i
  let m := ∏ i, ((M.map (Int.castRingHom (F i))).rank-w)
  have full : m ≤ 2^e := by
    apply (Finset.prod_le_prod' (s:=Finset.univ) (f:=(fun i ↦ (M.map (Int.castRingHom (F i))).rank-w))
      (g:=(fun i ↦ 2^(d i))) (fun i _ ↦ Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_comm w] using dimensions i))).trans_eq
    exact Finset.prod_pow_eq_pow_sum ..
  have pos : 0 < (2:ℕ)^e := by positivity
  have bound : slots m ≤ 2^e*2 := by unfold slots; split_ifs <;> omega
  apply count.trans ((Nat.mul_le_mul_right _ bound).trans_eq _)
  rw [← pow_succ,← pow_add]
  dsimp [e]
  congr 1
  omega

/-- Alice names the row profile, and Bob announces the entry. -/
theorem protocol {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]
    (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w : ℕ) (d : I → ℕ)
    (overlap : ∀ s, T.EdgeCut s → ∃ i, let R := M.map (Int.castRingHom (F i))
      rowRank R s + rowRank R (Finset.univ \ s) ≤ R.rank+w)
    (dimensions : ∀ i, (M.map (Int.castRingHom (F i))).rank ≤ w+2^(d i)) :
    ∃ p : Protocol X Y, p.cost ≤ (∑ i,d i)+w+3 ∧ ∀ x y, p.eval x y=M x y := by
  exact TwoMessageProtocol.few_rows M binary _ (profiles F M binary T cover w d overlap dimensions)

end LogRank.RowBranchProtocol
