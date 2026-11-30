import proofs.LogRank.AdaptiveRowBranch
import proofs.LogRank.RankWidthIncidence
import proofs.LogRank.BlockIndexRank

/-! The symmetric lookup matrix has large branch width on the rows and on
the columns, over every fixed finite choice of fields, despite a short
interactive protocol. -/

namespace LogRank.RowBranchWitness

open Matrix XorCoverProtocol BlockIndex SpanOverlapCut UniversalCompletion RankWidthTree

private theorem many (n : ℕ) : 2^n ≤ (rows (family ℤ 1 n)).card := by
  classical
  let L := family ℤ 1 n
  let send (w : Word n) : rows L := ⟨rowBits L (0,.inl w),(mem_rows ..).mpr ⟨(0,.inl w),rfl⟩⟩
  have inject : Function.Injective send := by
    intro u v h
    funext i
    have he := congrArg (fun a : rows L ↦ a.val (0,.inr i)) h
    change ((bit ℤ (u i) : ℤ) : Bit) = ((bit ℤ (v i) : ℤ) : Bit) at he
    cases hu : u i <;> cases hv : v i <;> simp_all [bit]
  simpa only [Fintype.card_coe,Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective send inject

/-- A hierarchy on either fixed player's inputs obeys the lower bound.
The same statement quantifies over all field lists and all covering trees. -/
theorem width_lower {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]
    (n d : ℕ) (size : 2*n ≤ 2^d) (T : RankWidthTree.Tree (Input 1 n))
    (cover : T.leaves=Finset.univ) (w : ℕ) (transpose : Bool) :
    let M := if transpose then (family ℤ 1 n).transpose else family ℤ 1 n
    (∀ s, T.EdgeCut s → ∃ i, let R := M.map (Int.castRingHom (F i))
      rowRank R s+rowRank R (Finset.univ \ s) ≤ R.rank+w) → n ≤ Fintype.card I*d+w+2 := by
  simp only [BlockIndex.symmetric,ite_self]
  intro overlaps
  have cap (i : I) : ((family ℤ 1 n).map (Int.castRingHom (F i))).rank ≤ w+2^d := by
    rw [cast_family,family_rank]
    omega
  have profiles := RowBranchProtocol.profiles F (family ℤ 1 n) (binary 1 n) T cover w
    (fun _ ↦ d) overlaps cap
  have exp := (many n).trans profiles
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at exp
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp exp

/-- Rank 2n over every field and a logarithmic two-way protocol coexist with
a nearly n lower bound on row-only and column-only one-field width. -/
theorem separation (n d : ℕ) (size : 2*n ≤ 2^d) (query : n+1 ≤ 2^d) :
    (∀ (K : Type*) [Field K], ((family ℤ 1 n).map (Int.castRingHom K)).rank = 2*n) ∧
    (∃ p : Protocol (Input 1 n) (Input 1 n), p.cost ≤ d+2 ∧ ∀ x y, p.eval x y=family ℤ 1 n x y) ∧
    ∀ (K : Type*) [Field K] (T : RankWidthTree.Tree (Input 1 n)) (_cover : T.leaves=Finset.univ) (w : ℕ)
      (transpose : Bool), let M := if transpose then (family ℤ 1 n).transpose else family ℤ 1 n
      (∀ s, T.EdgeCut s → let R := M.map (Int.castRingHom K)
        rowRank R s+rowRank R (Finset.univ \ s) ≤ R.rank+w) → n ≤ d+w+2 := by
  refine ⟨fun K _ ↦ by rw [cast_family,family_rank],
    short_protocol 1 n d (by simpa using query),?_⟩
  intro K _ T cover w transpose
  simp only [BlockIndex.symmetric,ite_self]
  intro overlaps
  have claim := width_lower (I:=Unit) (fun _ ↦ K) n d size T cover w transpose
  simp only [BlockIndex.symmetric,ite_self,Fintype.card_unit,one_mul] at claim
  exact claim (fun s e ↦ ⟨(),overlaps s e⟩)

private theorem covering {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    ∃ T : RankWidthTree.Tree X, T.leaves=Finset.univ := by
  have aux (s : Finset X) : ∃ T : RankWidthTree.Tree X, T.leaves=insert x₀ s := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.leaf x₀,by simp [Tree.leaves]⟩
    | insert x _ _ ih =>
      obtain ⟨U,hU⟩ := ih
      exact ⟨.fork (.leaf x) U,by ext z; simp [Tree.leaves,hU]⟩
  simpa using aux Finset.univ

private theorem all_independent {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (K : Type*) [Field K] (M : Matrix X Y ℤ) (x₀ : X)
    (full : (M.map (Int.castRingHom K)).rank = Fintype.card X) :
    AdaptiveRowBranch.rowTree (fun _ : Unit ↦ K) M 0 := by
  obtain ⟨T,cover⟩ := covering x₀
  refine ⟨T,cover,fun s _ ↦ ⟨(),?_⟩⟩
  let R := M.map (Int.castRingHom K)
  have bound (P : Finset X) : rowRank R P ≤ P.card :=
    (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe P)
  have sum := Nat.add_le_add (bound s) (bound (Finset.univ \ s))
  have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  change rowRank R s + rowRank R (Finset.univ \ s) ≤ (M.map (Int.castRingHom K)).rank+0
  rw [full,add_zero,← Finset.card_univ]
  omega

private theorem all_zero {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (K : Type*) [Field K] (x₀ : X) : AdaptiveRowBranch.rowTree (fun _ : Unit ↦ K) (0 : Matrix X Y ℤ) 0 := by
  obtain ⟨T,cover⟩ := covering x₀
  refine ⟨T,cover,fun s _ ↦ ⟨(),?_⟩⟩
  have cast : (0 : Matrix X Y ℤ).map (Int.castRingHom K) = 0 := by ext; simp
  have zero (P : Finset X) : rowRank (0 : Matrix X Y K) P=0 := Matrix.rank_zero
  dsimp only
  rw [cast,zero,zero]
  exact Nat.zero_le _

/-- After both players announce their input types, each of the four crossed
lookup blocks has width zero on one of its two sides. -/
theorem type_cells (n : ℕ) (i₀ : Fin n) (K : Type*) [Field K] :
    let W := Word n
    let L := @localEntry ℤ _ _ n
    let F := fun _ : Unit ↦ K
    AdaptiveRowBranch.rowTree F (L.submatrix (Sum.inl : W → Side n) Sum.inl) 0 ∧
    AdaptiveRowBranch.rowTree F (L.submatrix (Sum.inl : W → Side n) Sum.inr).transpose 0 ∧
    AdaptiveRowBranch.rowTree F (L.submatrix (Sum.inr : Fin n → Side n) Sum.inl) 0 ∧
    AdaptiveRowBranch.rowTree F (L.submatrix (Sum.inr : Fin n → Side n) Sum.inr) 0 := by
  have full : ((RankWidthIncidence.incidence (Fin n)).transpose.map (Int.castRingHom K)).rank = Fintype.card (Fin n) := by
    change ((RankWidthIncidence.incidence (Fin n)).map (Int.castRingHom K)).transpose.rank=_
    rw [Matrix.rank_transpose,RankWidthIncidence.rank_eq]
  exact ⟨all_zero (Y:=Word n) K (fun _ ↦ false),all_independent K _ i₀ full,
    all_independent K _ i₀ full,all_zero (Y:=Fin n) K i₀⟩

end LogRank.RowBranchWitness
