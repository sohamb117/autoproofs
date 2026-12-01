import proofs.LogRank.BilinearSignDimension
import Mathlib.Tactic

/-! On the full Boolean cube the coordinate signs are independent, as are
the constant parity and all degree-two square-free parities. These give
the exact ranks of the coordinate and row-product tables. -/

namespace LogRank.CubeMomentSharpness

open Finset Matrix Submodule BilinearSignDimension QuadraticPairIndices

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def sign (b : Bool) : ℝ := if b then -1 else 1

def cube (I : Type*) : Matrix I (I → Bool) ℝ := fun i x ↦ sign (x i)

omit [Fintype I] [DecidableEq I] in
theorem signs (i : I) (x : I → Bool) : (cube I i x)^2=1 := by
  cases h : x i <;> norm_num [cube,sign,h]

/-- Every Boolean word gives a distinct column of coordinate signs. -/
theorem col_injective (I : Type*) : Function.Injective (cube I).col := by
  intro x y h
  funext i
  have elem := congrFun h i
  change sign (x i) = sign (y i) at elem
  cases hx : x i <;> cases hy : y i <;> norm_num [sign,hx,hy] at elem ⊢

theorem columns_card (I : Type*) [Fintype I] [DecidableEq I] :
    (univ.image (cube I).col).card = 2^Fintype.card I := by
  classical
  rw [card_image_of_injective _ (col_injective I), card_univ, Fintype.card_fun,Fintype.card_bool]

private def parity (S : Finset I) (x : I → Bool) : ℝ := ∏ i∈S, sign (x i)

private theorem dot (S T : Finset I) :
    ∑ x : I → Bool, parity S x * parity T x =
      if S=T then (Fintype.card (I→Bool) : ℝ) else 0 := by
  classical
  by_cases eqn : S=T
  · subst T
    have sq (x : I → Bool) : parity S x * parity S x = 1 := by
      rw [parity,←prod_mul_distrib]
      apply prod_eq_one
      intro i _
      cases h : x i <;> norm_num [sign,h]
    simp [sq]
  · rw [if_neg eqn]
    obtain ⟨i,hi⟩ : ∃ i, ¬(i∈S ↔ i∈T) := by
      by_contra! h
      exact eqn (Finset.ext h)
    let factor (A : Finset I) (j : I) (b : Bool) := if j∈A then sign b else 1
    have expand (A : Finset I) (x : I→Bool) : parity A x = ∏ j, factor A j (x j) := by
      simp [factor,←Finset.prod_filter,parity]
    simp only [expand,←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun j b ↦ factor S j b * factor T j b)]
    apply Finset.prod_eq_zero (mem_univ i)
    by_cases memS : i∈S <;> by_cases memT : i∈T <;> simp_all [Fintype.sum_bool,factor,sign]

private theorem independent {J : Type*} [Fintype J] (p : J → Finset I) (distinct : Function.Injective p) :
    LinearIndependent ℝ (fun j ↦ parity (p j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c dep j
  have value (x : I→Bool) : ∑ a, c a * parity (p a) x = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun dep x
  have zero : ∑ a, c a * (∑ x : I→Bool, parity (p a) x * parity (p j) x) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [←mul_assoc,←Finset.sum_mul,value,zero_mul,Finset.sum_const_zero]
  have coeff : c j * (Fintype.card (I→Bool) : ℝ) = 0 := by
    simpa [dot,distinct.eq_iff,mul_ite] using zero
  exact (mul_eq_zero.mp coeff).resolve_right (by positivity)

theorem rank (I : Type*) [Fintype I] [DecidableEq I] : (cube I).rank = Fintype.card I := by
  classical
  have li : LinearIndependent ℝ (cube I).row := by
    convert independent (fun i : I ↦ ({i} : Finset I)) (by intro i j eqn; simpa using eqn) using 1
    funext i x
    simp [parity,cube,Matrix.row]
  rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card li]

private def label {I : Type*} [LinearOrder I] : Option (Pair I) → Finset I
  | none => ∅
  | some p => {p.val.1,p.val.2}

private theorem labels {I : Type*} [LinearOrder I] : Function.Injective (label (I:=I)) := by
  intro a b h
  cases a with
  | none => cases b with
            | none => rfl
            | some p => exact ((insert_nonempty _ _).ne_empty h.symm).elim
  | some p =>
    cases b with
    | none => simp [label] at h
    | some q =>
      have sets : ({p.val.1,p.val.2} : Set I) = {q.val.1,q.val.2} := by
        simpa [label] using congrArg (fun A : Finset I ↦ (A : Set I)) h
      rcases Set.pair_eq_pair_iff.mp sets with h | h
      · exact congrArg some (Subtype.ext (Prod.ext h.1 h.2))
      · exact (lt_asymm p.property (by simpa [h.1,h.2] using q.property)).elim

/-- The row products consist of the constant function on the diagonal
and one parity for each unordered pair off the diagonal. -/
theorem moment_rank (I : Type*) [Fintype I] [LinearOrder I] [Nonempty I] :
    (moments (cube I)).rank = 1+(Fintype.card I).choose 2 := by
  classical
  let v (p : Option (Pair I)) := parity (label p)
  have li : LinearIndependent ℝ v := independent label labels
  have generator (i j : I) (ne : i≠j) : parity ({i,j} : Finset I) = (moments (cube I)).row (i,j) := by
    funext x
    simp [parity,ne,moments,cube,Matrix.row]
  have same : Set.range (moments (cube I)).row = Set.range v := by
    ext f
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      rcases lt_trichotomy i j with h | h | h
      · exact ⟨some ⟨(i,j),h⟩,generator i j h.ne⟩
      · subst j
        refine ⟨none,?_⟩
        funext x
        change parity ∅ x = cube I i x * cube I i x
        simp only [parity,prod_empty]
        rw [←pow_two,signs]
      · refine ⟨some ⟨(j,i),h⟩,?_⟩
        rw [show v (some ⟨(j,i),h⟩) = (moments (cube I)).row (j,i) from generator j i h.ne]
        funext x
        exact mul_comm .. 
    · rintro ⟨p,rfl⟩
      cases p with
      | none =>
        obtain ⟨i⟩ := ‹Nonempty I›
        refine ⟨(i,i),?_⟩
        funext x
        change cube I i x * cube I i x = parity ∅ x
        rw [←pow_two,signs]
        simp [parity]
      | some p => exact ⟨p.val,(generator p.val.1 p.val.2 p.property.ne).symm⟩
  rw [Matrix.rank_eq_finrank_span_row,same,finrank_span_eq_card li,Fintype.card_option,card_pair,add_comm]

/-- With r≥1 coordinates, exactly 2ʳ columns occur, and the two ranks
are r and 1+choose(r,2). -/
theorem sharpness (r : ℕ) (hr : 0<r) :
    (univ.image (cube (Fin r)).col).card = 2^r ∧ (cube (Fin r)).rank = r ∧
      (moments (cube (Fin r))).rank = 1+r.choose 2 := by
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  refine ⟨by simpa using columns_card (Fin r), by simpa using rank (Fin r), ?_⟩
  have eqn := moment_rank (Fin r)
  rw [Fintype.card_fin] at eqn
  have switch (a b : Fintype (Fin r → Bool)) :
      @Matrix.rank _ _ ℝ a _ (moments (cube (Fin r))) = @Matrix.rank _ _ ℝ b _ (moments (cube (Fin r))) := by
    rw [Subsingleton.elim a b]
  exact (switch _ _).trans eqn

/-- The excess of the ordered row-product rank over the original rank is
exactly choose(r−1,2), while the logarithm of the column count is r. -/
theorem moment_excess (r : ℕ) (hr : 0<r) :
    (moments (cube (Fin r))).rank - (cube (Fin r)).rank = (r-1).choose 2 := by
  obtain ⟨_,linear,pair⟩ := sharpness r hr
  rw [pair,linear]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one,Nat.choose_succ_succ,Nat.choose_one_right]
  change 1 + (n + n.choose 2) - (n+1) = n.choose 2
  omega

end
end LogRank.CubeMomentSharpness
