import proofs.LogRank.BranchingAnchorTable
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

/-! Under uniform inputs the recursive branching table has rank exactly
four to the depth. The two feature matrices have orthogonal columns of
equal length, giving a common square singular value after normalization. -/

namespace LogRank.BranchingAnchorFlat

open BranchingAnchorTable Matrix Finset
open scoped BigOperators Classical
noncomputable section

private def Label : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Bool × Label n

private instance labelFintype (n : ℕ) : Fintype (Label n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Bool × Bool × Label n))

private theorem label_card (n : ℕ) : Fintype.card (Label n)=4^n := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (Bool × Bool × Label n)=_
    simp only [Fintype.card_prod,Fintype.card_bool,ih,pow_succ]
    omega

private def gate (right tag branch : Bool) := if right ∧ branch then !tag else tag

private def liftFeature {X I : Type*} (side : Bool) (M : Matrix X I ℝ) :
    Matrix (Bool × X × X) (Bool × Bool × I) ℝ := fun x z ↦
  if x.1=gate side z.1 z.2.1 then
    M (if z.2.1 then x.2.2 else x.2.1) z.2.2
  else 0

private def feature (side : Bool) : (n : ℕ) → Matrix (Input n) (Label n) ℝ
  | 0 => fun x _ ↦ signBit x
  | n+1 => liftFeature side (feature side n)

private theorem lift_dot {X I : Type*} [Fintype I]
    (A B : Matrix X I ℝ) (x y : Bool × X × X) :
    (liftFeature false A * (liftFeature true B).transpose) x y =
      if x.1=y.1 then (A*B.transpose) x.2.1 y.2.1 else (A*B.transpose) x.2.2 y.2.2 := by
  rcases x with ⟨a,x₀,x₁⟩
  rcases y with ⟨b,y₀,y₁⟩
  cases a <;> cases b <;>
    simp [Matrix.mul_apply,Matrix.transpose_apply,liftFeature,gate,
      Fintype.sum_prod_type,Fintype.sum_bool]

private theorem factors (n : ℕ) :
    (table n : Matrix (Input n) (Input n) ℝ)=(feature false n)*(feature true n).transpose := by
  induction n with
  | zero =>
    ext x y
    change signBit x*signBit y=∑ _ : Unit,signBit x*signBit y
    simp
  | succ n ih =>
    ext x y
    change (if x.1=y.1 then table n x.2.1 y.2.1 else table n x.2.2 y.2.2) =
      (liftFeature false (feature false n)*(liftFeature true (feature true n)).transpose) x y
    rw [lift_dot,←ih]

private theorem lift_centered {X I : Type*} [Fintype X] (s : Bool)
    (A : Matrix X I ℝ) (cent : ∀ i,∑ x,A x i=0) (l : Bool × Bool × I) :
    ∑ x,liftFeature s A x l=0 := by
  rcases l with ⟨b,c,i⟩
  cases s <;> cases b <;> cases c <;>
    simp [liftFeature,gate,Fintype.sum_prod_type,Fintype.sum_bool,cent,←Finset.mul_sum,smul_eq_mul]

private theorem feature_centered (s : Bool) (n : ℕ) (j : Label n) :
    ∑ x,feature s n x j=0 := by
  induction n with
  | zero =>
    change ∑ x : Bool,signBit x=0
    simp [Fintype.sum_bool,signBit]
  | succ n ih => exact lift_centered s _ ih j

private theorem lift_gram {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (s : Bool) (A : Matrix X I ℝ) (d : ℝ)
    (cent : ∀ i,∑ x,A x i=0)
    (diag : ∀ i j,∑ x,A x i*A x j=if i=j then d else 0)
    (z w : Bool × Bool × I) :
    ∑ x,liftFeature s A x z*liftFeature s A x w =
      if z=w then (Fintype.card X:ℝ)*d else 0 := by
  rcases z with ⟨b,c,i⟩
  rcases w with ⟨e,f,j⟩
  cases s <;> cases b <;> cases c <;> cases e <;> cases f <;>
    simp [liftFeature,gate,Fintype.sum_prod_type,Fintype.sum_bool,←Finset.mul_sum,
      ←Finset.sum_mul,smul_eq_mul,cent,diag,mul_ite]

private def weight (n : ℕ) : ℝ := (Fintype.card (Input n):ℝ)/2^n

private theorem weight_succ (n : ℕ) :
    weight (n+1)=(Fintype.card (Input n):ℝ)*weight n := by
  change (Fintype.card (Bool × Input n × Input n):ℝ)/2^(n+1)=_
  simp [weight,pow_succ]
  ring

private theorem gram (s : Bool) (n : ℕ) :
    (feature s n).transpose * (feature s n)=diagonal (fun _ ↦ weight n) := by
  classical
  induction n with
  | zero =>
    ext i j
    have same : i=j := Subsingleton.elim (α:=Unit) _ _
    subst j
    change (∑ x : Bool,signBit x*signBit x)= _
    have card : Fintype.card (Input 0)=2 := Fintype.card_bool
    norm_num [Matrix.diagonal_apply,weight,card,Fintype.sum_bool,signBit]
  | succ n ih =>
    ext i j
    have d (a b : Label n) : ∑ x,feature s n x a*feature s n x b =
        if a=b then weight n else 0 := by
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply] using
        congrFun (congrFun ih a) b
    change (∑ x,liftFeature s (feature s n) x i*liftFeature s (feature s n) x j) = _
    rw [lift_gram s _ _ (feature_centered s n) d,←weight_succ]
    by_cases h:i=j <;> simp [h,Matrix.diagonal_apply]

private theorem weight_pos (n : ℕ) : 0<weight n := by
  unfold weight
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)

/-- The uniform averaging operator has every nonzero squared singular
value equal to 1/4^n. The factor of the squared input cardinality converts
that statement to the usual unnormalized matrix identity. -/
theorem flat (n : ℕ) :
    let T : Matrix (Input n) (Input n) ℝ := table n
    T*T.transpose*T=((Fintype.card (Input n):ℝ)^2/(4:ℝ)^n) • T := by
  dsimp only
  let A := feature false n
  let B := feature true n
  have rep : (table n : Matrix (Input n) (Input n) ℝ)=A*B.transpose := factors n
  have assoc : (A*B.transpose)*(A*B.transpose).transpose*(A*B.transpose)=
      A*((B.transpose*B)*(A.transpose*A))*B.transpose := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [rep,assoc,show B.transpose*B=_ from gram true n,show A.transpose*A=_ from gram false n,
    Matrix.diagonal_mul_diagonal,←Matrix.smul_one_eq_diagonal,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  congr 1
  unfold weight
  rw [←sq,div_pow,←pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- The feature count is attained, including at depth zero. -/
theorem rank_eq (n : ℕ) : Matrix.rank (table n : Matrix (Input n) (Input n) ℝ)=4^n := by
  classical
  let A := feature false n
  let B := feature true n
  let T : Matrix (Input n) (Input n) ℝ := table n
  have rep : T=A*B.transpose := factors n
  have upper : T.rank≤Fintype.card (Label n) := by
    rw [rep]
    exact (Matrix.rank_mul_le_left A B.transpose).trans (Matrix.rank_le_card_width A)
  have h : A.transpose*T*B=diagonal (fun _ ↦ weight n*weight n) := by
    rw [rep]
    calc
      _ = (A.transpose*A)*(B.transpose*B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show A.transpose*A=_ from gram false n,show B.transpose*B=_ from gram true n,
                        Matrix.diagonal_mul_diagonal]
  have lower := (Matrix.rank_mul_le_left (A.transpose*T) B).trans (Matrix.rank_mul_le_right A.transpose T)
  rw [h,Matrix.rank_diagonal] at lower
  have nz := (mul_self_pos.mpr (weight_pos n).ne').ne'
  have e : {i : Label n // weight n*weight n≠0} ≃ Label n :=
    ⟨Subtype.val,fun i ↦ ⟨i,nz⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [Fintype.card_congr e] at lower
  rw [←label_card n]
  exact le_antisymm upper lower

end
end LogRank.BranchingAnchorFlat
