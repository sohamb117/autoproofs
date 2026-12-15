import proofs.LogRank.RankWidthIncidence
import proofs.LogRank.CentroidProtocol

/-! Complete subset–coordinate incidence separates the two-crossing-rank
condition from the one-sided condition with explicitly computable crossings. -/

namespace LogRank.OneSidedIncidence

open Matrix RankWidthTree RankWidthDrop RankCutProtocol UniversalCompletion

private def comb {A Z : Type*} (f : A → Z) (seed : A) : List A → RankWidthTree.Tree Z
  | [] => .leaf (f seed)
  | a :: rest => .fork (.leaf (f a)) (comb f seed rest)

private theorem mem_comb {A Z : Type*} [DecidableEq Z] (f : A → Z) (seed : A) (l : List A) (z : Z) :
    z ∈ (comb f seed l).leaves ↔ z = f seed ∨ ∃ a ∈ l, z = f a := by
  induction l with
  | nil => simp [comb,Tree.leaves]
  | cons a l ih => simp [comb,Tree.leaves,ih]; tauto

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A root forks into a comb of all rows and a comb of all columns. The two
seeds terminate the respective combs, so each label occurs exactly once. -/
noncomputable def separated_tree (x₀ : X) (y₀ : Y) : RankWidthTree.Tree (X ⊕ Y) :=
  .fork (comb Sum.inl x₀ (Finset.univ.erase x₀).toList)
    (comb Sum.inr y₀ (Finset.univ.erase y₀).toList)

theorem covers (x₀ : X) (y₀ : Y) : (separated_tree x₀ y₀).leaves = Finset.univ := by
  ext z
  simp only [Finset.mem_univ,iff_true,separated_tree,Tree.leaves,Finset.mem_union,mem_comb,
    Finset.mem_toList,Finset.mem_erase,Finset.mem_univ,and_true]
  cases z with
  | inl x => by_cases h : x = x₀; · exact Or.inl (Or.inl (by rw [h]))
             exact Or.inl (Or.inr ⟨x,h,rfl⟩)
  | inr y => by_cases h : y = y₀; · exact Or.inr (Or.inl (by rw [h]))
             exact Or.inr (Or.inr ⟨y,h,rfl⟩)

private theorem edge_subset {Z : Type*} [DecidableEq Z] {T : RankWidthTree.Tree Z} {s : Finset Z}
    (e : T.EdgeCut s) : s ⊆ T.leaves := by
  induction e with
  | left => exact Finset.subset_union_left
  | right => exact Finset.subset_union_right
  | downLeft _ ih => exact ih.trans Finset.subset_union_left
  | downRight _ ih => exact ih.trans Finset.subset_union_right

theorem pure_edges (x₀ : X) (y₀ : Y) (s : Finset (X ⊕ Y)) (e : (separated_tree x₀ y₀).EdgeCut s) :
    rowSide s = ∅ ∨ colSide s = ∅ := by
  let L : RankWidthTree.Tree (X ⊕ Y) := comb Sum.inl x₀ (Finset.univ.erase x₀).toList
  let R : RankWidthTree.Tree (X ⊕ Y) := comb Sum.inr y₀ (Finset.univ.erase y₀).toList
  have loc : s ⊆ L.leaves ∨ s ⊆ R.leaves := by
    change (RankWidthTree.Tree.fork L R).EdgeCut s at e
    cases e with
    | left => exact Or.inl Finset.Subset.rfl
    | right => exact Or.inr Finset.Subset.rfl
    | downLeft h => exact Or.inl (edge_subset h)
    | downRight h => exact Or.inr (edge_subset h)
  rcases loc with inL|inR
  · right
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro y hy
    have h := inL (Finset.mem_filter.mp hy).2
    simp [L,mem_comb] at h
  · left
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have h := inR (Finset.mem_filter.mp hx).2
    simp [R,mem_comb] at h

/-- The tree works for every finite matrix and every coefficient field. -/
theorem min_cross_zero {K : Type*} [Field K] (M : Matrix X Y K) (x₀ : X) (y₀ : Y)
    (s : Finset (X ⊕ Y)) (e : (separated_tree x₀ y₀).EdgeCut s) :
    min (blockRank M (rowSide s) (Finset.univ \ colSide s))
      (blockRank M (Finset.univ \ rowSide s) (colSide s)) = 0 := by
  rcases pure_edges x₀ y₀ s e with rows|cols
  · have bound := (sectionMatrix M (rowSide s) (Finset.univ \ colSide s)).rank_le_card_height
    change blockRank M _ _ ≤ _ at bound
    exact Nat.eq_zero_of_le_zero ((min_le_left _ _).trans (bound.trans (by simp [rows])))
  · have bound := (sectionMatrix M (Finset.univ \ rowSide s) (colSide s)).rank_le_card_width
    change blockRank M _ _ ≤ _ at bound
    exact Nat.eq_zero_of_le_zero ((min_le_right _ _).trans (bound.trans (by simp [cols])))

/-- Restricting an existing global protocol gives crossing protocols on any tree. -/
theorem cross_of_protocol (M : Matrix X Y ℤ) (T : RankWidthTree.Tree (X ⊕ Y)) (b : ℕ)
    (p : Protocol X Y) (bound : p.cost ≤ b) (ev : ∀ x y, p.eval x y = M x y) :
    CentroidProtocol.Cross M T b := by
  have cell (P : Finset X) (Q : Finset Y) : Works M P Q b :=
    ⟨p.restrict Subtype.val Subtype.val,by simpa only [Protocol.cost_restrict] using bound,
      fun x y ↦ (Protocol.eval_restrict ..).trans (ev x.val y.val)⟩
  exact fun _ _ ↦ ⟨cell _ _,cell _ _⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- Bob names his column of the local rectangle and Alice returns its entry. -/
theorem works_of_column_count (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1)
    (P : Finset X) (Q : Finset Y) (d : ℕ) (few : Q.card ≤ 2^d) : Works M P Q (d+1) := by
  let reply (y : Q) : Protocol Q P := .bob (fun x ↦ decide (M x.val y.val = 1)) (.leaf 1) (.leaf 0)
  obtain ⟨p,cost,eval⟩ := XorCoverProtocol.announce d 1 (by simpa only [Fintype.card_coe] using few) id reply
    (fun _ ↦ le_rfl)
  refine ⟨ResidueProtocol.swap p,by simpa only [ResidueProtocol.swap_cost] using cost,?_⟩
  intro x y
  rw [ResidueProtocol.swap_eval,eval]
  rcases binary x.val y.val with h|h <;> simp [reply,Protocol.eval,h,Matrix.submatrix]

/-- Complete incidence admits zero minimum crossing rank over all fields and
short crossing protocols, whereas every decomposition with both crossing
ranks bounded by w requires at least (card Y - 2)/2 width. -/
theorem incidence_separation (y₀ : Y) (d : ℕ) (size : Fintype.card Y ≤ 2^d) :
    let M := RankWidthIncidence.incidence Y
    ∃ T : RankWidthTree.Tree ((Y → Bool) ⊕ Y), T.leaves = Finset.univ ∧
      (∀ (K : Type*) [Field K] s, T.EdgeCut s →
        min (blockRank (M.map (Int.castRingHom K)) (rowSide s) (Finset.univ \ colSide s))
          (blockRank (M.map (Int.castRingHom K)) (Finset.univ \ rowSide s) (colSide s)) = 0) ∧
      CentroidProtocol.Cross M T (d+1) ∧
      ∀ (K : Type*) [Field K] (T' : RankWidthTree.Tree ((Y → Bool) ⊕ Y)) (w : ℕ),
        (∀ x, Sum.inl x ∈ T'.leaves) → Width (M.map (Int.castRingHom K)) T' w → Fintype.card Y ≤ 2*w+2 := by
  let x₀ : Y → Bool := fun _ ↦ false
  refine ⟨separated_tree x₀ y₀,covers x₀ y₀,fun K _ s e ↦ min_cross_zero _ x₀ y₀ s e,?_,?_⟩
  · have work (P : Finset (Y → Bool)) (Q : Finset Y) : Works (RankWidthIncidence.incidence Y) P Q (d+1) := by
      apply works_of_column_count
      · intro x y
        cases h : x y <;> simp [RankWidthIncidence.incidence,h]
      · exact Q.card_le_univ.trans size
    exact fun _ _ ↦ ⟨work _ _,work _ _⟩
  · exact fun K _ T w cover width ↦ RankWidthIncidence.linear_width Y K T cover w width

end LogRank.OneSidedIncidence
