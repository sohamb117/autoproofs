import proofs.LogRank.OneSidedCutRank
import proofs.LogRank.FieldRankGadgets
import proofs.LogRank.ModThreeIntersection
import Mathlib.Algebra.Field.ZMod

/-! Explicit dense corners can lose rank in one characteristic and preserve
the entire parent rank in another. All density statements count input labels. -/

namespace LogRank.DenseFieldDropWitness

open Matrix FieldRankGadgets FieldIndependent ModThreeIntersection

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev ResidueRows (n : ℕ) := (Word n × Fin 3) ⊕ Word n

/-- Add the coordinate row vectors so the whole table has full column rank.
The residue rows occupy three quarters of all rows. -/
noncomputable def residueTable (n : ℕ) : Matrix (ResidueRows n) (Word n) ℤ := by
  classical exact fromRows (hits ℤ n) 1

theorem residue_binary (n : ℕ) : Binary (residueTable n) := by
  classical
  rintro (x|x) y
  · exact binary_hits n x y
  · change (1 : Matrix (Word n) (Word n) ℤ) x y = 0 ∨ _ = 1
    by_cases h : x=y <;> simp [residueTable,Matrix.one_apply,h]

theorem residue_parent_rank (K : Type*) [Field K] (n : ℕ) :
    ((residueTable n).map (Int.castRingHom K)).rank = 2^n := by
  classical
  let A := (residueTable n).map (Int.castRingHom K)
  have eqn : A.submatrix Sum.inr id = (1 : Matrix (Word n) (Word n) K) := by
    ext x y; by_cases h : x=y <;> simp [A,residueTable,Matrix.submatrix,Matrix.one_apply,h]
  have le := IntegerRankReduction.submatrix_le A Sum.inr id
  rw [eqn,Matrix.rank_one] at le
  exact (le_antisymm A.rank_le_card_width le).trans (card_word n)

private theorem residue_corner (K : Type*) [Field K] (n : ℕ) :
    ((residueTable n).submatrix Sum.inl id).map (Int.castRingHom K) = hits K n := by
  ext x y
  simp [residueTable,hits,Matrix.submatrix,Matrix.map_apply]

/-- The designated slab retains full parent rank away from characteristic
three, even as ternary rank grows at most quadratically in n. -/
theorem residue_slab (n : ℕ) :
    Binary (residueTable n) ∧
    4*Fintype.card (Word n × Fin 3) = 3*Fintype.card (ResidueRows n) ∧
    (∀ (K : Type*) [Field K], ((residueTable n).map (Int.castRingHom K)).rank=2^n) ∧
    (∀ (K : Type*) [Field K], (3:K) ≠ 0 →
      (((residueTable n).submatrix Sum.inl id).map (Int.castRingHom K)).rank=2^n) ∧
    (((residueTable n).submatrix Sum.inl id).map (Int.castRingHom (ZMod 3))).rank ≤ 1+(n+1)^2 := by
  refine ⟨residue_binary n,?_,fun K _ ↦ residue_parent_rank K n,?_,?_⟩
  · simp only [ResidueRows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; omega
  · intro K _ h
    rw [residue_corner,full_rank h]
  · rw [residue_corner]
    exact ternary_rank_upper n

/-- Starting at eight coordinates this same three-quarter-density slab
at least halves the parent rank in characteristic three. -/
theorem ternary_half (n : ℕ) (hn : 8 ≤ n) :
    2*(((residueTable n).submatrix Sum.inl id).map (Int.castRingHom (ZMod 3))).rank ≤
      ((residueTable n).map (Int.castRingHom (ZMod 3))).rank := by
  rw [residue_parent_rank]
  have low := (residue_slab.{0,0} n).2.2.2.2
  apply (Nat.mul_le_mul_left 2 low).trans
  clear low
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ (2:ℕ) j]
    have grow : 1+(j+1+1)^2 ≤ 2*(1+(j+1)^2) := by nlinarith
    nlinarith

abbrev Base := Fin 3 ⊕ Unit

private noncomputable def reorder : Base ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)

private def leftBase (K : Type*) [Ring K] : Matrix Base Base K :=
  fromBlocks (clique K 2) 0 0 (1 : Matrix Unit Unit K)

private noncomputable def rightBase (K : Type*) [Ring K] : Matrix Base Base K :=
  (clique K 3).submatrix reorder reorder

private theorem left_rank (K : Type*) [Field K] [DecidableEq K] :
    (leftBase K).rank = if (2:K)=0 then 3 else 4 := by
  rw [leftBase,rank_block_sum,Matrix.rank_one,clique_rank]
  norm_num
  split_ifs <;> simp_all

private theorem right_rank (K : Type*) [Field K] [DecidableEq K] :
    (rightBase K).rank = if (3:K)=0 then 3 else 4 := by
  rw [rightBase,Matrix.rank_submatrix,clique_rank]
  simp

/-- A direct sum of n copies on independent four-coordinate blocks. -/
def Tiles : ℕ → Type
  | 0 => Fin 0
  | n+1 => Base ⊕ Tiles n

instance tilesFintype (n : ℕ) : Fintype (Tiles n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 0))
  | succ n ih => exact inferInstanceAs (Fintype (Base ⊕ Tiles n))

private theorem tiles_card (n : ℕ) : Fintype.card (Tiles n)=4*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Base ⊕ Tiles n)=_
    rw [Fintype.card_sum,ih, Nat.mul_succ]
    have : Fintype.card Base = 4 := by decide
    omega

private def tile {K : Type*} [Zero K] (B : Matrix Base Base K) :
    (n : ℕ) → Matrix (Tiles n) (Tiles n) K
  | 0 => 0
  | n+1 => fromBlocks B 0 0 (tile B n)

private theorem tile_rank {K : Type*} [Field K] (B : Matrix Base Base K) (n : ℕ) :
    (tile B n).rank=B.rank*n := by
  induction n with
  | zero => rw [tile, Matrix.rank_zero, Nat.mul_zero]
  | succ n ih =>
    rw [tile,rank_block_sum,ih,Nat.mul_succ,Nat.add_comm]

private theorem cast_tile {K : Type*} [Field K] (B : Matrix Base Base ℤ) (n : ℕ) :
    (tile B n).map (Int.castRingHom K)=tile (B.map (Int.castRingHom K)) n := by
  induction n with
  | zero => ext x; exact Fin.elim0 x
  | succ n ih =>
    ext (x|x) (y|y) <;> simp [tile,Matrix.map_apply]
    exact congrFun (congrFun ih x) y

private theorem cast_left (K : Type*) [Field K] : (leftBase ℤ).map (Int.castRingHom K)=leftBase K := by
  ext (x|x) (y|y) <;> simp [leftBase,clique,Matrix.map_apply,Matrix.one_apply]

private theorem cast_right (K : Type*) [Field K] : (rightBase ℤ).map (Int.castRingHom K)=rightBase K := by
  ext x y
  simp [rightBase,clique,Matrix.map_apply,Matrix.submatrix,Matrix.one_apply]

/-- One table with two complementary half-density rank-drop certificates. -/
noncomputable def paired (n : ℕ) : Matrix (Tiles n ⊕ Tiles n) (Tiles n) ℤ :=
  fromRows (tile (leftBase ℤ) n) (tile (rightBase ℤ) n)

private theorem binary_tile (M : Matrix Base Base ℤ) (binary : Binary M) (n : ℕ) : Binary (tile M n) := by
  induction n with
  | zero => intro x; exact Fin.elim0 x
  | succ n ih => rintro (x|x) (y|y) <;> simp [tile] <;> first | exact binary _ _ | exact ih _ _

theorem paired_binary (n : ℕ) : Binary (paired n) := by
  have left : Binary (leftBase ℤ) := by
    rintro (x|x) (y|y) <;> simp [leftBase,clique,Matrix.one_apply]
    split_ifs <;> simp_all
  have right : Binary (rightBase ℤ) := by
    intro x y
    simp [rightBase,clique,Matrix.submatrix,Matrix.one_apply]
    split_ifs <;> simp_all
  rintro (x|x) y
  · exact binary_tile _ left n x y
  · exact binary_tile _ right n x y

private theorem paired_ranks (K : Type*) [Field K] [DecidableEq K] (n : ℕ) :
    let M := (paired n).map (Int.castRingHom K)
    (M.submatrix Sum.inl id).rank = (if (2:K)=0 then 3 else 4)*n ∧
    (M.submatrix Sum.inr id).rank = (if (3:K)=0 then 3 else 4)*n := by
  constructor
  · change ((tile (leftBase ℤ) n).map (Int.castRingHom K)).rank=_
    rw [cast_tile,cast_left,tile_rank,left_rank]
  · change ((tile (rightBase ℤ) n).map (Int.castRingHom K)).rank=_
    rw [cast_tile,cast_right,tile_rank,right_rank]

theorem paired_parent (K : Type*) [Field K] (n : ℕ) :
    ((paired n).map (Int.castRingHom K)).rank=4*n := by
  classical
  let M := (paired n).map (Int.castRingHom K)
  have high := M.rank_le_card_width
  rw [tiles_card] at high
  apply le_antisymm high
  obtain ⟨left,right⟩ := paired_ranks K n
  by_cases h : (2:K)=0
  · have h' : (3:K) ≠ 0 := by
      intro z
      have : (1:K)=0 := by linear_combination z-h
      exact one_ne_zero this
    rw [if_neg h'] at right
    exact right ▸ IntegerRankReduction.submatrix_le M Sum.inr id
  · rw [if_neg h] at left
    exact left ▸ IntegerRankReduction.submatrix_le M Sum.inl id

/-- In characteristic two only the left slab loses rank; in characteristic
three only the right slab does. Both keep the entire real rank. Each has
exactly half the row labels and all columns. -/
theorem complementary_slabs (n : ℕ) :
    Binary (paired n) ∧
    2*Fintype.card (Tiles n)=Fintype.card (Tiles n ⊕ Tiles n) ∧
    (∀ (K : Type*) [Field K], ((paired n).map (Int.castRingHom K)).rank=4*n) ∧
    (let M := (paired n).map (Int.castRingHom (ZMod 2))
     (M.submatrix Sum.inl id).rank=3*n ∧ (M.submatrix Sum.inr id).rank=4*n) ∧
    (let M := (paired n).map (Int.castRingHom (ZMod 3))
     (M.submatrix Sum.inl id).rank=4*n ∧ (M.submatrix Sum.inr id).rank=3*n) ∧
    (let M := (paired n).map (Int.castRingHom ℝ)
     (M.submatrix Sum.inl id).rank=4*n ∧ (M.submatrix Sum.inr id).rank=4*n) := by
  refine ⟨paired_binary n,by simp [Fintype.card_sum,two_mul],fun K _ ↦ paired_parent K n,?_,?_,?_⟩
  · simpa only [if_pos (by decide : (2:ZMod 2)=0),if_neg (by decide : (3:ZMod 2)≠0)] using paired_ranks (ZMod 2) n
  · simpa only [if_neg (by decide : (2:ZMod 3)≠0),if_pos (by decide : (3:ZMod 3)=0)] using paired_ranks (ZMod 3) n
  · simpa only [if_neg (by norm_num : (2:ℝ)≠0),if_neg (by norm_num : (3:ℝ)≠0)] using paired_ranks ℝ n

end LogRank.DenseFieldDropWitness
