import proofs.LogRank.BlockIndexRank
import proofs.LogRank.HereditaryXorGrowth

/-! A symmetric lookup matrix whose word rows may be drawn from an arbitrary
binary code. Row sets are taken with duplicate profiles removed. -/

namespace LogRank.CodedLookup

open Matrix LogRank.XorCoverProtocol LogRank.UniversalCompletion

variable {I Q : Type*}

def readBit (K : Type*) [Zero K] [One K] (z : Bit) : K := if z=0 then 0 else 1

def table (K : Type*) [Zero K] [One K] (w : I → Row Q) : Matrix (I ⊕ Q) (I ⊕ Q) K
  | .inl i, .inr j | .inr j, .inl i => readBit K (w i j)
  | .inl _, .inl _ | .inr _, .inr _ => 0

theorem symmetric (K : Type*) [Zero K] [One K] (w : I → Row Q) :
    (table K w).transpose = table K w := by
  ext (i|q) (i|q) <;> rfl

theorem binary (w : I → Row Q) (x y : I ⊕ Q) : table ℤ w x y = 0 ∨ table ℤ w x y = 1 := by
  cases x <;> cases y <;> simp [table, readBit] <;> exact Classical.em _

theorem rank_upper [Fintype I] [Fintype Q] (K : Type*) [Field K] (w : I → Row Q) :
    (table K w).rank ≤ 2*Fintype.card Q := by
  let B : Matrix I Q K := fun i j ↦ readBit K (w i j)
  have eqn : (table K w).submatrix (Equiv.refl _) (Equiv.sumComm Q I) =
      fromBlocks B 0 0 B.transpose := by
    ext (i|j) (j|i) <;> rfl
  have eqr := congrArg Matrix.rank eqn
  rw [rank_submatrix, FieldRankGadgets.rank_block_sum, rank_transpose] at eqr
  have bound := B.rank_le_card_width
  omega

noncomputable def wordProfile (w : I → Row Q) (i : I) : Row (I ⊕ Q) := rowBits (table ℤ w) (.inl i)

theorem word_value (w : I → Row Q) (i : I) (q : Q) : wordProfile w i (.inr q) = w i q := by
  change ((readBit ℤ (w i q) : ℤ) : Bit) = w i q
  generalize w i q = z
  fin_cases z <;> decide

theorem word_short (w : I → Row Q) (h : ℕ) (hw : ShortSumInjective w h) :
    ShortSumInjective (wordProfile w) h := by
  intro U Z hU hZ he
  apply hw U Z hU hZ
  funext q
  have := congrFun he (.inr q)
  simpa only [Finset.sum_apply,word_value] using this

/-- At most one extra profile per coordinate can occur in any selection of rows. -/
theorem selected_words [Fintype I] [Fintype Q] (w : I → Row Q) (A : Finset (Row (I ⊕ Q)))
    (ha : A ⊆ rows (table ℤ w)) :
    ∃ T : Finset I, (∀ i ∈ T, wordProfile w i ∈ A) ∧ A.card ≤ T.card + Fintype.card Q ∧
      A.card ≤ Fintype.card I + Fintype.card Q := by
  classical
  let T := Finset.univ.filter (fun i ↦ wordProfile w i ∈ A)
  let F (q : Q) := rowBits (table ℤ w) (.inr q)
  have inc : A ⊆ T.image (wordProfile w) ∪ Finset.univ.image F := by
    intro a h
    obtain ⟨i,rfl⟩ := (mem_rows _ _).mp (ha h)
    rcases i with i|q
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem F (Finset.mem_univ q))
  have bound : A.card ≤ T.card + Fintype.card Q := (Finset.card_le_card inc).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      (Finset.card_image_le.trans (Finset.card_univ (α := Q)).le)))
  exact ⟨T,fun i hi ↦ (Finset.mem_filter.mp hi).2,bound,
    bound.trans (Nat.add_le_add_right (Finset.card_le_univ T) _)⟩

/-- Each coordinate holder sends the index to the word holder. -/
theorem short_protocol [Fintype Q] (w : I → Row Q) (d : ℕ) (hd : Fintype.card Q+1 ≤ 2^d) :
    ∃ p : Protocol (I ⊕ Q) (I ⊕ Q), p.cost ≤ d+2 ∧ ∀ x y, p.eval x y = table ℤ w x y := by
  classical
  let e := Fintype.equivFin Q
  let g : I ⊕ Q → BlockIndex.Input 1 (Fintype.card Q)
    | .inl i => (0,.inl (fun j ↦ decide (w i (e.symm j) ≠ 0)))
    | .inr q => (0,.inr (e q))
  obtain ⟨p,hp,ep⟩ := BlockIndex.short_protocol 1 (Fintype.card Q) d (by simpa using hd)
  refine ⟨p.restrict g g, by simpa [Protocol.cost_restrict] using hp, ?_⟩
  rintro (i|q) (j|r) <;> rw [Protocol.eval_restrict,ep] <;>
    simp [g,BlockIndex.family,BlockIndex.localEntry,BlockIndex.bit,table,readBit,ite_not]

/-- The actual matrix on a set of distinct binary row profiles. -/
def selected {Y : Type*} (A : Finset (Row Y)) : Matrix A Y ℝ := fun a y ↦ readBit ℝ (a.val y)

theorem selected_rank_lower {Y : Type*} [Fintype Y] (A : Finset (Row Y)) :
    A.card ≤ 2^(selected A).rank := by
  classical
  have bin (a : A) (y : Y) : selected A a y = 0 ∨ selected A a y = 1 := by
    simp [selected,readBit]
    exact Classical.em _
  have hi : Function.Injective (selected A).row := by
    intro a b hab
    apply Subtype.ext
    funext y
    have hh := congrFun hab y
    change readBit ℝ (a.val y) = readBit ℝ (b.val y) at hh
    generalize a.val y = u, b.val y = v at *
    fin_cases u <;> fin_cases v <;> norm_num [readBit] at *
  simpa only [Fintype.card_coe] using ProfileProtocol.card_rows bin hi

/-- The whole family contains one distinct row for each codeword. -/
theorem many_rows [Fintype I] [Fintype Q] (w : I → Row Q) (h : ℕ) (hh : 0<h)
    (hw : ShortSumInjective w h) : Fintype.card I ≤ (rows (table ℤ w)).card := by
  classical
  let f (i : I) : rows (table ℤ w) := ⟨wordProfile w i,(mem_rows _ _).mpr ⟨.inl i,rfl⟩⟩
  have hi : Function.Injective f := by
    intro i j eqn
    have e : wordProfile w i = wordProfile w j := congrArg Subtype.val eqn
    have hs := word_short w h hw {i} {j} (by simpa using hh) (by simpa using hh) (by simpa using e)
    simpa using hs
  simpa using Fintype.card_le_of_injective f hi

/-- The selection keeps its real rank at most the number of bit positions
times two. The operation retains all the original columns. -/
theorem selected_rank_le [Fintype I] [Fintype Q] (w : I → Row Q) (A : Finset (Row (I ⊕ Q)))
    (ha : A ⊆ rows (table ℤ w)) : (selected A).rank ≤ (table ℝ w).rank := by
  classical
  have repr (a : A) : ∃ x, rowBits (table ℤ w) x = a.val := (mem_rows _ _).mp (ha a.property)
  choose pick hp using repr
  have cv (x y : I ⊕ Q) : readBit ℝ (rowBits (table ℤ w) x y) = table ℝ w x y := by
    rcases x with i|q <;> rcases y with j|r <;> simp [rowBits,table,readBit]
  have e : selected A = (table ℝ w).submatrix pick id := by
    ext a y
    change readBit ℝ (a.val y) = table ℝ w (pick a) y
    rw [← hp a,cv]
  let P := (1 : Matrix (I ⊕ Q) (I ⊕ Q) ℝ).submatrix pick (Equiv.refl _)
  have p : P * table ℝ w = (table ℝ w).submatrix pick id :=
    Matrix.one_submatrix_mul pick (Equiv.refl _) _
  rw [e,← p]
  exact Matrix.rank_mul_le_right P _

/-- A protocol for the original matrix restricts to any set of distinct rows. -/
theorem selected_protocol [Fintype I] [Fintype Q] (w : I → Row Q) (A : Finset (Row (I ⊕ Q)))
    (ha : A ⊆ rows (table ℤ w)) (e : ℕ) (he : Fintype.card Q+1 ≤ 2^e) :
    ∃ p : Protocol A (I ⊕ Q), p.cost ≤ e+2 ∧
      ∀ (a : A) y, p.eval a y = readBit ℤ (a.val y) := by
  classical
  have repr (a : A) : ∃ x, rowBits (table ℤ w) x = a.val := (mem_rows _ _).mp (ha a.property)
  choose pick hp using repr
  obtain ⟨p,cost,ev⟩ := short_protocol w e he
  refine ⟨p.restrict pick id, by simpa [Protocol.cost_restrict] using cost, ?_⟩
  intro a y
  rw [Protocol.eval_restrict,ev,← hp a]
  rcases binary w (pick a) y with hy|hy <;> simp [rowBits,readBit,hy]

end LogRank.CodedLookup
