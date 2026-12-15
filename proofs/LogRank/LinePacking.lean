import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cauchy--Schwarz bounds the number of pivot coordinates that a dense
family of nearly full, pairwise linearly intersecting sets can share. -/

namespace LogRank.LinePacking

open Finset

variable {D X : Type*} [DecidableEq X]

theorem estimate (G : Finset D) (J : Finset X) (line : D → Finset X) (m c : ℕ)
    (pos : 0<G.card) (size : ∀ i∈G,(line i).card≤m)
    (meet : ∀ i∈G,∀ j∈G,i≠j → ((line i)∩(line j)).card≤1)
    (many : ∀ i∈G,m-c≤(J∩line i).card) :
    G.card*(m-c)^2 ≤ J.card*(m+G.card) := by
  classical
  let a (i : D) (x : X) : ℕ := if x∈line i then 1 else 0
  let degree (x : X) := ∑ i∈G, a i x
  have count (i : D) : (∑ x∈J,a i x)=(J∩line i).card := by
    simp [a,Finset.filter_mem_eq_inter]
  have first : G.card*(m-c) ≤ ∑ x∈J,degree x := by
    unfold degree
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i∈G,(m-c) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi ↦ (many i hi).trans_eq (count i).symm)
  have entry (i j : D) :
      (∑ x∈J, a i x*a j x)=(J∩(line i∩line j)).card := by
    have equal (x : X) : a i x*a j x = if x∈line i∩line j then 1 else 0 := by
      by_cases l : x∈line i <;> by_cases r : x∈line j <;> simp [a,l,r]
    simp only [equal,Finset.sum_boole,Finset.filter_mem_eq_inter,Nat.cast_id]
  have pairBound (i : D) (hi : i∈G) : (∑ j∈G, ∑ x∈J,a i x*a j x) ≤ m+G.card := by
    calc
      _ ≤ ∑ j∈G,((if i=j then m else 0)+1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [entry]
        have subset := Finset.card_le_card (s:=J∩(line i∩line j)) Finset.inter_subset_right
        by_cases eq : i=j
        · subst j
          simpa only [if_true,Finset.inter_self] using (subset.trans (by simpa only [Finset.inter_self] using (size i hi).trans (Nat.le_succ m)))
        · simpa [eq] using subset.trans (meet i hi j hj eq)
      _ = _ := by simp [Finset.sum_add_distrib,hi]
  have second : (∑ x∈J,degree x^2) ≤ G.card*(m+G.card) := by
    have product (x:X) : degree x^2 = ∑ i∈G, ∑ j∈G,a i x*a j x := by
      unfold degree
      rw [pow_two,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.mul_sum ..)
    simp only [product]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i∈G,∑ j∈G,∑ x∈J,a i x*a j x := Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ ≤ ∑ _i∈G,(m+G.card) := Finset.sum_le_sum pairBound
      _ = _ := by simp
  have cauchy : (∑ x∈J,degree x)^2 ≤ J.card* ∑ x∈J,degree x^2 := sq_sum_le_card_mul_sum_sq
  have bound := (Nat.pow_le_pow_left first 2).trans (cauchy.trans (Nat.mul_le_mul_left J.card second))
  have scaled : G.card*(G.card*(m-c)^2) ≤ G.card*(J.card*(m+G.card)) := by
    convert bound using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left scaled pos

/-- Near-maximal fibers must occur on at least one in 2f line labels
when the union of their cubes has density at least 1/f. -/
theorem good_lines (G : Finset D) (k : D → ℕ) (m c f : ℕ)
    (cap : ∀ i∈G,k i≤m) (scale : 2*f≤2^c)
    (dense : G.card*2^m≤f*∑ i∈G,2^(k i)) :
    G.card ≤ 2*f*(G.filter (fun i ↦ m-c≤k i)).card := by
  classical
  let T := G.filter (fun i ↦ m-c≤k i)
  have bound (i : D) (hi : i∈G) :
      (2*f)*2^(k i) ≤ (if m-c≤k i then (2*f)*2^m else 0)+2^m := by
    by_cases good : m-c≤k i
    · simp only [good,if_true]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (cap i hi))).trans (Nat.le_add_right _ _)
    · simp only [good,if_false,zero_add]
      have exp : c+k i≤m := by omega
      exact (Nat.mul_le_mul_right _ scale).trans ((pow_add 2 c (k i)).symm.le.trans
        (Nat.pow_le_pow_right (by decide) exp))
  have total := Finset.sum_le_sum bound
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at total
  have eval : (∑ i∈G,if m-c≤k i then (2*f)*2^m else 0)=T.card*((2*f)*2^m) := by
    rw [←Finset.sum_filter]; simp [T]
  rw [eval] at total
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have scaled : (2:ℕ)^m*G.card ≤ (2:ℕ)^m*(2*f*T.card) := by nlinarith
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

/-- A line count of at least m²/H forces the uncovered coordinates to
number at most (2c+H)m. -/
theorem deficit (b s m c H : ℕ) (pos : 0<b) (small : s≤m^2) (lines : m^2≤H*b)
    (packed : b*(m-c)^2≤s*(m+b)) : m^2≤s+(2*c+H)*m := by
  have truncated : m^2 ≤ (m-c)^2+2*c*m := by
    by_cases h : c≤m
    · have e := Nat.sub_add_cancel h
      nlinarith [Nat.zero_le (c^2),congrArg (fun t : ℕ ↦ t^2) e]
    · have opposite : m≤c := by omega
      nlinarith [Nat.mul_le_mul_right m opposite]
  have c1 := Nat.mul_le_mul_left b truncated
  have c2 := Nat.mul_le_mul_right m small
  have c3 := Nat.mul_le_mul_right m lines
  have total : b*m^2≤b*(s+(2*c+H)*m) := by nlinarith
  exact Nat.le_of_mul_le_mul_left total pos

end LogRank.LinePacking
