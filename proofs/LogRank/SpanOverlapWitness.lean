import proofs.LogRank.SpanOverlapProtocol
import proofs.LogRank.OneSidedIncidence

/-! A fixed decomposition with independent global rows and unbounded
hereditary diagonal defect. Removing the private columns identifies each
pair of rows bearing the same coordinate. -/

namespace LogRank.SpanOverlapWitness

open Matrix RankWidthDrop RankCutProtocol CentroidProtocol SpanOverlapCut UniversalCompletion

abbrev Row (I : Type*) := Bool × I
abbrev Col (I : Type*) := Bool × (Bool × I)

variable (I : Type*) [Fintype I] [DecidableEq I]

def table : Matrix (Row I) (Col I) ℤ := fun x y ↦
  if x.2 = y.2.2 ∧ (y.1 = false ∨ x.1 = y.2.1) then 1 else 0

omit [Fintype I] in
theorem binary (x : Row I) (y : Col I) : table I x y = 0 ∨ table I x y = 1 := by
  unfold table
  split <;> simp

variable (K : Type*) [Field K]

/-- Private columns contain a complete identity minor on every set of rows. -/
theorem row_rank (P : Finset (Row I)) : rowRank ((table I).map (Int.castRingHom K)) P = P.card := by
  let M := (table I).map (Int.castRingHom K)
  let A := sectionMatrix M P Finset.univ
  let pick (x : P) : ↥(Finset.univ : Finset (Col I)) := ⟨(true,x.val),Finset.mem_univ _⟩
  have eye : A.submatrix id pick = (1 : Matrix P P K) := by
    ext x y
    by_cases h : x=y
    · subst y
      simp [A,M,pick,table,Matrix.submatrix,Matrix.one_apply]
    · have different : ¬(x.val.2 = y.val.2 ∧ x.val.1 = y.val.1) :=
        fun u ↦ h (Subtype.ext (Prod.ext u.2 u.1))
      simp [A,M,pick,table,Matrix.submatrix,Matrix.one_apply,h,different]
  have low := IntegerRankReduction.submatrix_le A id pick
  rw [eye,Matrix.rank_one,Fintype.card_coe] at low
  exact le_antisymm (A.rank_le_card_height.trans_eq (Fintype.card_coe P)) low

theorem full_rank : ((table I).map (Int.castRingHom K)).rank = 2*Fintype.card I := by
  let M := (table I).map (Int.castRingHom K)
  have upper := M.rank_le_card_height
  have lower := IntegerRankReduction.submatrix_le M (Subtype.val : ↥(Finset.univ : Finset (Row I)) → Row I)
    (Subtype.val : ↥(Finset.univ : Finset (Col I)) → Col I)
  change rowRank M Finset.univ ≤ M.rank at lower
  rw [show rowRank M Finset.univ = (Finset.univ : Finset (Row I)).card from row_rank I K _] at lower
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool] using le_antisymm upper lower

theorem row_overlap (U : Finset (Row I)) :
    rowRank ((table I).map (Int.castRingHom K)) U + rowRank ((table I).map (Int.castRingHom K)) (Finset.univ \ U) =
      ((table I).map (Int.castRingHom K)).rank := by
  rw [row_rank,row_rank,full_rank,Nat.add_comm,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
  simp [Row]

def rowCopies (U : Finset Bool) : Finset (Row I) := Finset.univ.filter (fun x ↦ x.1 ∈ U)
def sharedCols (V : Finset Bool) : Finset (Col I) := Finset.univ.filter (fun y ↦ y.1=false ∧ y.2.1 ∈ V)

/-- Any nonempty selection of shared row and column copies repeats the same
identity matrix, preserving rank exactly. This covers both diagonals, both
crossings, and the whole shared rectangle. -/
theorem shared_rank (U V : Finset Bool) (u : U.Nonempty) (v : V.Nonempty) :
    rk K (table I) (rowCopies I U) (sharedCols I V) = Fintype.card I := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  let P := rowCopies I U
  let Q := sharedCols I V
  let A := sectionMatrix ((table I).map (Int.castRingHom K)) P Q
  let idx (x : P) := x.val.2
  let jdx (y : Q) := y.val.2.2
  have repeated : A = (1 : Matrix I I K).submatrix idx jdx := by
    ext x y
    have isShared : y.val.1 = false := (Finset.mem_filter.mp y.property).2.1
    by_cases same : x.val.2=y.val.2.2 <;> simp [A,table,Matrix.submatrix,Matrix.one_apply,isShared,idx,jdx,same]
  have upper := IntegerRankReduction.submatrix_le (1 : Matrix I I K) idx jdx
  rw [← repeated,Matrix.rank_one] at upper
  let row (i : I) : P := ⟨(a,i),by simp [P,rowCopies,ha]⟩
  let col (i : I) : Q := ⟨(false,b,i),by simp [Q,sharedCols,hb]⟩
  have extract : A.submatrix row col = (1 : Matrix I I K) := by rw [repeated]; rfl
  have lower := IntegerRankReduction.submatrix_le A row col
  rw [extract,Matrix.rank_one] at lower
  exact le_antisymm upper lower

/-- The descendant side selects copy `false` on rows and columns alike. -/
def cut : Finset (Row I ⊕ Col I) := Finset.univ.filter
  (fun z ↦ Sum.elim (fun x : Row I ↦ x.1) (fun y : Col I ↦ y.2.1) z = false)

/-- On the shared rectangle the parent and all four children of this cut
have rank equal to the number of coordinates. -/
theorem fixed_cut_ranks :
    let P := rowCopies I Finset.univ
    let Q := sharedCols I Finset.univ
    rk K (table I) P Q = Fintype.card I ∧ ∀ i j : Bool,
      rk K (table I) (side P (atRows P (cut I)) i) (side Q (atCols Q (cut I)) j) = Fintype.card I := by
  let P := rowCopies I Finset.univ
  let Q := sharedCols I Finset.univ
  have pl : atRows P (cut I) = rowCopies I {false} := by ext x; simp [P,atRows,rowCopies,rowSide,cut]
  have qr : atCols Q (cut I) = sharedCols I {false} := by ext y; simp [Q,atCols,sharedCols,colSide,cut]
  have pr : P \ atRows P (cut I) = rowCopies I {true} := by
    rw [pl]; ext x; cases x with | mk b i => cases b <;> simp [P,rowCopies]
  have qs : Q \ atCols Q (cut I) = sharedCols I {true} := by
    rw [qr]; ext y; obtain ⟨b,a,i⟩ := y; cases b <;> cases a <;> simp [Q,sharedCols]
  have row_side (i : Bool) : side P (atRows P (cut I)) i = rowCopies I {!i} := by
    cases i
    · exact pr
    · exact pl
  have col_side (j : Bool) : side Q (atCols Q (cut I)) j = sharedCols I {!j} := by
    cases j
    · exact qs
    · exact qr
  refine ⟨shared_rank I K _ _ Finset.univ_nonempty Finset.univ_nonempty,?_⟩
  intro i j
  change rk K (table I) (side P (atRows P (cut I)) i) (side Q (atCols Q (cut I)) j) = _
  rw [row_side,col_side]
  exact shared_rank I K _ _ (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)

/-- This particular tree edge forces the diagonal defect to be at least the
number of coordinates, in every field. -/
theorem defect_lower (T : RankWidthTree.Tree (Row I ⊕ Col I)) (edge : T.EdgeCut (cut I))
    (w : ℕ) (bound : Defect K (table I) T w) : Fintype.card I ≤ w := by
  let P := rowCopies I Finset.univ
  let Q := sharedCols I Finset.univ
  let L := atRows P (cut I)
  let S := atCols Q (cut I)
  obtain ⟨whole,children⟩ := fixed_cut_ranks I K
  have first : rk K (table I) L S = Fintype.card I := children true true
  have second : rk K (table I) (P \ L) (Q \ S) = Fintype.card I := children false false
  have bd : rk K (table I) L S + rk K (table I) (P \ L) (Q \ S) ≤ rk K (table I) P Q+w :=
    bound P Q (cut I) edge
  rw [first,second,whole] at bd
  omega

/-- Global row-span separation holds at every edge, independently of the tree. -/
theorem separated (F : Type*) [Field F] (T : RankWidthTree.Tree (Row I ⊕ Col I)) :
    SpanOverlapProtocol.Separated K F (table I) T 0 0 :=
  fun s _ ↦ Or.inl (by rw [row_overlap]; omega)

/-- Alice names one of the 2n row labels and Bob announces the entry, which
also gives direct protocols on the two crossings of every edge. -/
theorem cheap_cross (T : RankWidthTree.Tree (Row I ⊕ Col I)) (d : ℕ) (size : 2*Fintype.card I ≤ 2^d) :
    Cross (table I) T (d+1) := by
  let reply (x : Row I) : Protocol (Row I) (Col I) := .bob (fun y ↦ decide (table I x y = 1)) (.leaf 1) (.leaf 0)
  have count : Fintype.card (Row I) ≤ 2^d := by simpa only [Row,Fintype.card_prod,Fintype.card_bool] using size
  obtain ⟨p,cost,ev⟩ := XorCoverProtocol.announce d 1 count id reply (fun _ ↦ le_rfl)
  apply OneSidedIncidence.cross_of_protocol (table I) T (d+1) p cost
  intro x y
  rw [ev]
  rcases binary I x y with h|h <;> simp [reply,h,Protocol.eval]

private theorem exists_tree {Z : Type*} [DecidableEq Z] (S : Finset Z) (hs : S.Nonempty) :
    ∃ T : RankWidthTree.Tree Z, T.leaves=S := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert z s hz ih =>
    by_cases h : s.Nonempty
    · obtain ⟨T,hT⟩ := ih h
      exact ⟨.fork (.leaf z) T,by ext x; simp [RankWidthTree.Tree.leaves,hT]⟩
    · have eqn := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨.leaf z,by simp [RankWidthTree.Tree.leaves,eqn]⟩

/-- Realize the obstructing cut in a full tree. -/
theorem covering_tree (i₀ : I) : ∃ T : RankWidthTree.Tree (Row I ⊕ Col I),
    T.leaves = Finset.univ ∧ T.EdgeCut (cut I) := by
  let U := cut I
  let V := Finset.univ \ U
  obtain ⟨L,hL⟩ := exists_tree U ⟨Sum.inl (false,i₀),by simp [U,cut]⟩
  obtain ⟨R,hR⟩ := exists_tree V ⟨Sum.inl (true,i₀),by simp [V,U,cut]⟩
  refine ⟨.fork L R,?_,?_⟩
  · rw [RankWidthTree.Tree.leaves,hL,hR]; ext z; simp [V]
  · change (RankWidthTree.Tree.fork L R).EdgeCut U
    rw [← hL]
    exact .left L R

/-- On the same covering tree, global row overlap is zero over every field,
all crossings cost at most d+1, and the hereditary diagonal defect is ≥ n. -/
theorem fixed_tree_separation (i₀ : I) (d : ℕ) (size : 2*Fintype.card I ≤ 2^d) :
    ∃ T : RankWidthTree.Tree (Row I ⊕ Col I), T.leaves = Finset.univ ∧
      SpanOverlapProtocol.Separated K K (table I) T 0 0 ∧ Cross (table I) T (d+1) ∧
      ∀ w, Defect K (table I) T w → Fintype.card I ≤ w := by
  obtain ⟨T,cov,e⟩ := covering_tree I i₀
  exact ⟨T,cov,separated I K K T,cheap_cross I T d size,defect_lower I K T e⟩

end LogRank.SpanOverlapWitness
