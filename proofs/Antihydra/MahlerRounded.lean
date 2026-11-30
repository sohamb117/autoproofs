import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Antihydra.MahlerRounded

open Finset

noncomputable def orbit (α : ℝ) (n : ℕ) : ℝ := α*(3/2:ℝ)^n
noncomputable def nearest (α : ℝ) (n : ℕ) : ℤ := ⌊orbit α n+1/2⌋
noncomputable def error (α : ℝ) (n : ℕ) : ℝ := orbit α n - nearest α n
noncomputable def carry (α : ℝ) (n : ℕ) : ℤ := 2*nearest α (n+1)-3*nearest α n

theorem error_bounds (α : ℝ) (n : ℕ) : -(1/2) ≤ error α n ∧ error α n < 1/2 := by
  have l := Int.floor_le (orbit α n+1/2)
  have r := Int.lt_floor_add_one (orbit α n+1/2)
  unfold error nearest
  constructor <;> linarith

theorem recurrence (α : ℝ) (n : ℕ) :
    (carry α n:ℝ) = 3*error α n-2*error α (n+1) := by
  unfold error carry orbit
  push_cast
  rw [pow_succ]
  ring

theorem carry_bounds (α : ℝ) (n : ℕ) : -2 ≤ carry α n ∧ carry α n ≤ 2 := by
  obtain ⟨l,u⟩ := error_bounds α n
  obtain ⟨v,w⟩ := error_bounds α (n+1)
  have m := recurrence α n
  have a : (-3:ℝ) < (carry α n : ℝ) := by linarith
  have b : (carry α n:ℝ) < 3 := by linarith
  have ai : (-3:ℤ) < carry α n := by exact_mod_cast a
  have bi : carry α n < 3 := by exact_mod_cast b
  omega

theorem far_endpoint (α : ℝ) (n : ℕ) (hn : carry α n ≠ 0) :
    1/5 ≤ |error α n| ∨ 1/5 ≤ |error α (n+1)| := by
  by_contra! h
  have l := abs_lt.mp h.1
  have r := abs_lt.mp h.2
  have c := recurrence α n
  have a : (-1:ℝ) < (carry α n : ℝ) := by linarith [l.1,r.2]
  have b : (carry α n : ℝ) < 1 := by linarith [l.2,r.1]
  have ai : (-1:ℤ) < carry α n := by exact_mod_cast a
  have bi : carry α n < 1 := by exact_mod_cast b
  omega

/-- Sparse nearest-integer carries give the signed vector at any starting time. -/
theorem window_identity (α : ℝ) (n k : ℕ) :
    3^k*nearest α n + (∑ t ∈ range k, carry α (n+t)*2^t*3^(k-1-t)) =
      2^k*nearest α (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have terms : (∑ t ∈ range k, carry α (n+t)*2^t*3^(k+1-1-t)) =
        3*(∑ t ∈ range k, carry α (n+t)*2^t*3^(k-1-t)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      have h := mem_range.mp ht
      rw [show k+1-1-t=(k-1-t)+1 by omega,pow_succ]
      ring
    rw [sum_range_succ,terms]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,pow_succ]
    have eq : carry α (n+k) = 2*nearest α (n+(k+1))-3*nearest α (n+k) := by
      simp [carry,Nat.add_assoc]
    rw [eq]
    linarith only [congrArg (fun y : ℤ => 3*y) ih]

def register (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 3*register c n + 2^n*c n

theorem register_eq (c : ℕ → ℤ) (k : ℕ) :
    register c k = ∑ t ∈ range k, c t*2^t*3^(k-1-t) := by
  induction k with
  | zero => simp [register]
  | succ k ih =>
    rw [register,ih,sum_range_succ,mul_sum]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    rw [mul_comm ((2:ℤ)^k)]
    congr 1
    apply sum_congr rfl
    intro t ht
    have h := mem_range.mp ht
    rw [show k-t=(k-1-t)+1 by omega,pow_succ]
    ring

private theorem pow_two_mod (k : ℕ) : (2:ℤ)^k%3=1 ∨ (2:ℤ)^k%3=2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Int.mul_emod]
    rcases ih with h|h <;> rw [h] <;> decide

/-- Every nonempty signed subsum has a unique least 3-adic order.
    Pass zero for the unselected coefficients. -/
theorem register_nonzero (c : ℕ → ℤ) (k : ℕ) (bounds : ∀ i < k, -2 ≤ c i ∧ c i ≤ 2)
    (present : ∃ i < k, c i ≠ 0) : register c k ≠ 0 := by
  induction k with
  | zero => simp at present
  | succ k ih =>
    intro z
    rw [register] at z
    have dv : (3:ℤ) ∣ 2^k*c k := ⟨-register c k,by linarith only [z]⟩
    have md := Int.emod_eq_zero_of_dvd dv
    rw [Int.mul_emod] at md
    have f := bounds k (by omega)
    have ck : c k = 0 := by
      rcases pow_two_mod k with m|m <;> rw [m] at md <;> omega
    rw [ck,mul_zero,add_zero] at z
    obtain ⟨i,hi,ne⟩ := present
    have smaller : i < k := by
      have h : i ≠ k := by rintro rfl; exact ne ck
      omega
    exact ih (fun j hj => bounds j (by omega)) ⟨i,smaller,ne⟩ (by omega)

theorem register_abs (c : ℕ → ℤ) (k : ℕ) (b : ∀ i < k, |c i| ≤ 2) :
    |register c k| ≤ 2*((3:ℤ)^k-2^k) := by
  induction k with
  | zero => simp [register]
  | succ k ih =>
    have u := ih (fun j hj => b j (by omega))
    have v := b k (by omega)
    calc
      |register c (k+1)| ≤ |3*register c k| + |2^k*c k| := abs_add_le _ _
      _ ≤ 3*(2*((3:ℤ)^k-2^k)) + 2^k*2 := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 3),
          abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^k)]
        gcongr
      _ = _ := by rw [pow_succ,pow_succ]; ring

/-- A positive leading integer at least three dominates every signed subsum. -/
theorem leading_sum_positive (b : ℤ) (hb : 3 ≤ b) (c : ℕ → ℤ) (k : ℕ)
    (bc : ∀ i < k, |c i| ≤ 2) : 0 < 3^k*b+register c k := by
  have h := (abs_le.mp (register_abs c k bc)).1
  have p := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℤ) ≤ 3^k)
  linarith only [h,p,pow_pos (by decide : (0:ℤ) < 3) k,pow_pos (by decide : (0:ℤ) < 2) k]

#print axioms window_identity
#print axioms far_endpoint
#print axioms register_nonzero
#print axioms leading_sum_positive

end Antihydra.MahlerRounded
