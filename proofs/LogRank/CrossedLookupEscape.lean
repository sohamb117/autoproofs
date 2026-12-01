import proofs.LogRank.CrossedCubeProtocol
import proofs.LogRank.SignedRankTerminal

/-! One public address class of crossed lookup is inexpensive on the
full opposite side. Removing it strictly lowers ordinary Boolean rank. -/

namespace LogRank.CrossedLookupEscape

open Finset Matrix CubeMomentSharpness CrossedCubeMoments CrossedCubeProtocol
open UniversalCompletion MultiplicativeFoldProtocol XorCoverProtocol
open scoped Kronecker

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Distinct column labels give distinct complete Boolean profiles. -/
theorem inject_cols (I : Type*) [DecidableEq I] : Function.Injective (bit I).col := by
  classical
  intro ⟨u,i⟩ ⟨v,j⟩ h
  have words : u=v := by
    funext k
    have e := congrFun h (k,fun _ ↦ false)
    cases hu:u k <;> cases hv:v k <;> simp_all [bit,Matrix.col]
  subst v
  have indices : i=j := by
    by_contra diff
    have e := congrFun h (i,fun t ↦ decide (t=i))
    cases hu : u i <;> simp [bit,Matrix.col,hu,diff,Ne.symm diff] at e
  subst j
  rfl

/-- The same holds on the row side by the exchange symmetry of XOR. -/
theorem inject_rows (I : Type*) [DecidableEq I] : Function.Injective (bit I).row := by
  intro ⟨i,u⟩ ⟨j,v⟩ eqn
  have col : (bit I).col (u,i)=(bit I).col (v,j) := by
    funext x
    have h := congrFun eqn (x.2,x.1)
    change (if xor (u x.1) (x.2 i) then (1 : ℤ) else 0) = (if xor (v x.1) (x.2 j) then 1 else 0)
    simpa only [bit,Matrix.row_apply,Bool.xor_comm] using h
  have both := inject_cols I col
  exact Prod.ext (congrArg Prod.snd both) (congrArg Prod.fst both)

omit [DecidableEq I] in
/-- Bob sends his address and the bit at Alice's fixed address; Alice
can then announce the answer. -/
theorem slice (a : I) (d : ℕ) (cap : Fintype.card I ≤ 2^d) :
    ∃ p : Protocol (I×(I→Bool)) ((I→Bool)×I),p.cost≤d+2 ∧
      ∀ x y,x.1=a → p.eval x y=bit I x y := by
  classical
  let X := I×(I→Bool)
  let Y := (I→Bool)×I
  let out (j : I) (v : Bool) : Protocol Y X := .bob (fun x ↦ xor v (x.2 j)) (.leaf 1) (.leaf 0)
  let answer (j : I) : Protocol Y X := .alice (fun y ↦ y.1 a) (out j true) (out j false)
  obtain ⟨p,dp,ok⟩ := announce d 2 cap (fun y : Y ↦ y.2) answer (fun _ ↦ by simp [answer,out,Protocol.cost])
  refine ⟨ResidueProtocol.swap p,by simpa only [ResidueProtocol.swap_cost] using dp,?_⟩
  intro x y same
  rw [ResidueProtocol.swap_eval,ok]
  cases e : y.1 a <;> cases g : x.2 y.2 <;> simp [bit,same,answer,out,Protocol.eval,e,g]

abbrev Rest (a : I) := {x : I×(I→Bool) // x.1≠a}

/-- The sign table on the remaining addresses factors through a cube
with one fewer coordinate in its left factor. -/
theorem rest_rank (a : I) :
    ((crossed I).submatrix (Subtype.val : Rest a → I×(I→Bool)) id).rank ≤
      (Fintype.card I-1)*Fintype.card I := by
  classical
  let J := {k : I // k≠a}
  let C := (cube I).submatrix (Subtype.val : J → I) id
  let B := C ⊗ₖ (cube I).transpose
  let f (x : Rest a) : J×(I→Bool) := (⟨x.val.1,x.property⟩,x.val.2)
  have sub := IntegerRankReduction.submatrix_le B f id
  have eqn : B.submatrix f id = (crossed I).submatrix (Subtype.val : Rest a → _) id := rfl
  rw [eqn] at sub
  have count : Fintype.card J=Fintype.card I-1 := by
    simp [J,Fintype.card_subtype_compl]
  have cols : (cube I).transpose.rank=Fintype.card I := (Matrix.rank_transpose _).trans (CubeMomentSharpness.rank I)
  have upper : B.rank≤(Fintype.card I-1)*Fintype.card I := by
    rw [show B.rank=C.rank*(cube I).transpose.rank from DenseArbitraryPrimeWitness.rank_kronecker ..,cols,←count]
    exact Nat.mul_le_mul_right _ C.rank_le_card_height
  exact sub.trans upper

/-- Removing a single address slab lowers the real rank of the Boolean
matrix itself as soon as there are at least three addresses. -/
theorem strict_drop (n : ℕ) (large : 3≤n) (a : Fin n) :
    (((bit (Fin n)).submatrix (Subtype.val : Rest a → _) id).map (Int.castRingHom ℝ)).rank <
      ((bit (Fin n)).map (Int.castRingHom ℝ)).rank := by
  let M := bit (Fin n)
  let C := M.submatrix (Subtype.val : Rest a → _) id
  have le := SignedRankTerminal.raw_le C (fun x y ↦ binary _ x.val y)
  have signedRest : signMatrix C=(crossed (Fin n)).submatrix (Subtype.val : Rest a → _) id :=
    congrArg (fun T : Matrix _ _ ℝ ↦ T.submatrix (Subtype.val : Rest a→_) id) (signed (Fin n))
  rw [signedRest] at le
  have rest := rest_rank a
  rw [Fintype.card_fin] at rest
  have parent := sign_rank M (binary _)
  change (signMatrix (bit (Fin n))).rank≤(M.map (Int.castRingHom ℝ)).rank+1 at parent
  rw [signed,(ranks n (by omega)).1] at parent
  change (C.map (Int.castRingHom ℝ)).rank<(M.map (Int.castRingHom ℝ)).rank
  obtain ⟨u,eqn⟩ := Nat.exists_eq_add_of_le large
  have gap : (n-1)*n+2<n^2 := by
    rw [eqn,show 3+u-1=2+u by omega]
    nlinarith
  omega

omit [Fintype I] in
/-- The address class is precisely the disagreement fiber of two actual
columns; both columns use the same public index. -/
theorem address_disagreement (a : I) (x : I × (I → Bool)) :
    bit I x ((fun _ ↦ false),a) ≠ bit I x ((fun j ↦ decide (j=a)),a) ↔ x.1=a := by
  by_cases h : x.1=a <;> cases w : x.2 a <;> simp [bit,h,w]

end
end LogRank.CrossedLookupEscape
