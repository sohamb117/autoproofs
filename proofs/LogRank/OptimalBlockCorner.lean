import proofs.LogRank.SignedPivotOptimalBarrier
import proofs.LogRank.VarianceBlockApprox
import proofs.LogRank.ApproximateBlockCorners

/-! Pair the positive and negative terms with the same index in the
minimum signed presentation of the cancellation example. -/

namespace LogRank.OptimalBlockCorner

open Finset CancellationBarrier SignedPivotOptimalBarrier SignedPivot VarianceBlockApprox

def pattern {n : ℕ} (i : I n) : Row n → Option Bool
  | .inl x => if i∈x then some false else none
  | .inr j => if j=i then some true else none

def term {n : ℕ} (i : I n) (p : Option Bool) : SlimCol n → ℤ
  | .inl j => if i=j ∧ p.isSome then 1 else 0
  | .inr y => if i∈y ∧ p=some true then 1 else 0

/-- The three patterns evaluate the two original opposite-sign rectangles. -/
theorem paired {n : ℕ} (i : I n) (x : Row n) (y : SlimCol n) :
    term i (pattern i x) y =
      flag (row n (.inl i) x)*flag (col n (.inl i) y) -
      flag (row n (.inr i) x)*flag (col n (.inr i) y) := by
  cases x <;> cases y <;> simp [term,pattern,row,col,flag] <;> split_ifs <;> simp_all

theorem total {n : ℕ} (x : Row n) (y : SlimCol n) :
    (∑ i,term i (pattern i x) y)=slim ℤ n x y := by
  rw [← value_eq]
  simp only [paired,value,Fintype.sum_sum_type,neg,Bool.false_eq_true,if_false,if_true,one_mul,
    neg_one_mul,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,sub_eq_add_neg,Finset.sum_add_distrib]

private theorem sparse {S X : Type*} [DecidableEq S] (f : X→Option S) (x z : X) :
    Bad (fun i a ↦ if f a=some i then (1:ℤ) else 0) x z ↔
    ∃ a b,f x=some a ∧ f z=some b ∧ a≠b := by
  constructor
  · rintro ⟨i,j,ij,hi,hj⟩
    change (if f x=some i then (1:ℤ) else 0)≠(if f z=some i then 1 else 0) at hi
    change (if f x=some j then (1:ℤ) else 0)≠(if f z=some j then 1 else 0) at hj
    by_cases xi : f x=some i <;> by_cases zi : f z=some i <;>
      by_cases xj : f x=some j <;> by_cases zj : f z=some j <;> simp_all <;> aesop
  · rintro ⟨i,j,xi,zj,diff⟩
    exact ⟨i,j,diff,by simp [xi,zj,diff.symm],by simp [xi,zj,diff]⟩

def active {n : ℕ} (y : Finset (I n)) : Row n → Option (I n)
  | .inl _ => none
  | .inr j => if j∈y then some j else none

private theorem subsetTerm {n : ℕ} (i : I n) (x : Row n) (y : Finset (I n)) :
    term i (pattern i x) (.inr y) = if active y x=some i then 1 else 0 := by
  cases x <;> simp [term,pattern,active]
  split_ifs <;> simp_all <;> aesop

/-- Probe columns vary in one block. -/
theorem probes {n : ℕ} (j : I n) :
    badPairs (fun i x ↦ term i (pattern i x) (.inl j))=0 := by
  classical
  have no (x z : Row n) : ¬ Bad (fun i a ↦ term i (pattern i a) (.inl j)) x z := by
    rintro ⟨i,k,ik,hi,hk⟩
    by_cases a : i=j <;> by_cases b : k=j <;> simp_all [term]
  simp [badPairs,neighbors,no]

/-- The ordered bad pairs in a subset column are the distinct active markers. -/
theorem subsets {n : ℕ} (y : Finset (I n)) :
    badPairs (fun i x ↦ term i (pattern i x) (.inr y))=y.card*(y.card-1) := by
  classical
  let H := fun i x ↦ if active y x=some i then (1:ℤ) else 0
  have left (s : Finset (I n)) : neighbors H (.inl s)=∅ := by
    ext z
    simp [mem_neighbors,H,sparse,active]
  have right (k : I n) : neighbors H (.inr k)=
      if k∈y then (y.erase k).map Function.Embedding.inr else ∅ := by
    ext z
    rw [mem_neighbors]
    rcases z with s|j <;> by_cases a : k∈y <;> simp [H,sparse,active,a,and_comm]
  simp_rw [subsetTerm]
  change (∑ x,(neighbors H x).card)=_
  rw [Fintype.sum_sum_type]
  simp only [left,card_empty,sum_const_zero,zero_add,right]
  have cnt (k : I n) :
      (if k∈y then (y.erase k).map (Function.Embedding.inr : I n ↪ Row n) else ∅).card =
      if k∈y then y.card-1 else 0 := by
    by_cases a : k∈y <;> simp [a,card_erase_of_mem]
  simp only [cnt,←Finset.sum_filter]
  simp

/-- A block predicts each probe with no errors and each subset column with
at most n marker errors. Cleaning a real basis produces this exact corner. -/
theorem corner {n : ℕ} (j₀ : I n) (budget : 12*n^2≤2^n+n) :
    ∃ L : Finset (Row n),∃ Q : Finset (SlimCol n),
      Fintype.card (Row n)≤6*L.card ∧ Fintype.card (SlimCol n)≤n*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,slim ℝ n x y=slim ℝ n z y := by
  classical
  letI : Nonempty (I n) := ⟨j₀⟩
  let tag : SlimCol n → I n := Sum.elim id (fun _ ↦ j₀)
  let E : SlimCol n → Finset (Row n) := Sum.elim (fun _ ↦ ∅) (fun y ↦ y.map Function.Embedding.inr)
  apply ApproximateBlockCorners.corner (slim ℝ n) pattern tag E n n 3 (by simp) (by simp)
  · rintro (j|y)
    · simp [E]
    · simpa [E] using y.card_le_univ
  · rintro (j|y) x hx z hz eqn
    · change pattern j x=pattern j z at eqn
      have eval (a : Row n) : slim ℝ n a (.inl j)=if (pattern j a).isSome then 1 else 0 := by
        change family ℝ n a (.inl (.inl j))=_
        rw [basis_column]
        cases a <;> simp [pattern,basis,bit]
      rw [eval,eval,eqn]
    · have zero (a : Row n) (good : a∉E (.inr y)) : slim ℝ n a (.inr y)=0 := by
        cases a with
        | inl s => exact string_entry n s y
        | inr k =>
          have out : k∉y := by simpa [E,Function.Embedding.inr] using good
          exact (marker_entry n k y).trans (by simp [bit,out])
      rw [zero x hx,zero z hz]
  · rw [slim_rank]
    simpa [Row,I,pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using budget

/-- The rank-cleaning budget holds from dimension eleven onward. -/
theorem budget_of_eleven {n : ℕ} (hn : 11≤n) : 12*n^2≤2^n+n := by
  suffices h : 12*n^2≤2^n by omega
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    calc
      12*(k+1)^2 ≤ 2*(12*k^2) := by
        nlinarith [Nat.mul_le_mul_right k (show 3≤k by omega)]
      _ ≤ 2*2^k := Nat.mul_le_mul_left _ ih
      _ = 2^k*2 := Nat.mul_comm _ _

end LogRank.OptimalBlockCorner
