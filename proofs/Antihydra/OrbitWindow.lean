import proofs.Antihydra.Proof
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

namespace Antihydra.OrbitWindow

def digit (n : ℕ) : ℕ := (height n 8 % 2 == 0).toNat

def scaled (n : ℕ) : ℕ := 2^n * (height n 8 - 1)

theorem scaled_step (n : ℕ) : scaled (n+1)=3*scaled n+2^n*digit n := by
  unfold scaled digit
  rw [← numerator_bits, bits, numerator, bits_length, numerator_bits]

theorem scaled_bounds (n : ℕ) : 7*3^n ≤ scaled n ∧ scaled n+2^n ≤ 8*3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hd : digit n ≤ 1 := by unfold digit; cases (height n 8 % 2 == 0) <;> decide
    have h := Nat.mul_le_mul_left (2^n) hd
    rw [scaled_step]
    simp only [pow_succ]
    constructor <;> nlinarith only [ih.1,ih.2,h,Nat.zero_le (2^n*digit n)]

def weightSum (n m : ℕ) : ℕ := ∑ i ∈ Finset.range m, 2^(n+i)*3^(m-1-i)*digit (n+i)

private theorem weightSum_succ (n m : ℕ) :
    weightSum n (m+1)=3*weightSum n m+2^(n+m)*digit (n+m) := by
  simp only [weightSum,Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
    pow_zero,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [show m-i=(m-1-i)+1 by omega,pow_succ]
  ring

/-- Holds for every window in the extended actual seed-8 orbit. -/
theorem scaled_window (n m : ℕ) :
    scaled (n+m)=3^m*scaled n + weightSum n m := by
  induction m with
  | zero => simp [weightSum]
  | succ m ih =>
    rw [← Nat.add_assoc, scaled_step, ih, weightSum_succ, pow_succ]
    ring

/-- The place-2 linear form in the dyadic-window argument is divisible
    by the exact power required for the Subspace Theorem estimate. -/
theorem window_dvd (n : ℕ) :
    2^(2*n) ∣ 3^n*scaled n+weightSum n n := by
  rw [← scaled_window, show n+n=2*n by omega]
  exact dvd_mul_right _ _

theorem window_first_coordinate (n : ℕ) :
    7*9^n ≤ 3^n*scaled n ∧ 3^n*scaled n ≤ 8*9^n ∧ 3^n ∣ 3^n*scaled n := by
  have eq : 9^n=3^n*3^n := by rw [←mul_pow]; norm_num
  have lo := Nat.mul_le_mul_left (3^n) (scaled_bounds n).1
  have hi := Nat.mul_le_mul_left (3^n) (le_trans (Nat.le_add_right _ _) (scaled_bounds n).2)
  rw [eq]
  exact ⟨by nlinarith only [lo],by nlinarith only [hi],dvd_mul_right _ _⟩

/-- Count of the actual even positions in a window. -/
theorem evens_window_card (n m : ℕ) :
    evens (n+m) = evens n + ((Finset.range m).filter
      (fun i => height (n+i) 8 % 2 = 0)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,evens,ih,Finset.range_succ]
    by_cases h : height (n+m) 8 % 2 = 0 <;> simp [h, Finset.filter_insert, Nat.add_assoc]

/-- Every contributing window coordinate is small compared with the first
    coordinate: the ratio is at most (2/3)^n / 7. -/
theorem weight_upper {n i : ℕ} (lo : n ≤ i) (hi : i < 2*n) :
    2^i * 3^(2*n-1-i) ≤ 2^n*3^n := by
  let d := i-n
  let k := 2*n-1-i
  have id : i=n+d := by dsimp [d]; omega
  have hk : d+k≤n := by dsimp [d,k]; omega
  change 2^i*3^k ≤ _
  calc 2^i*3^k = 2^n*(2^d*3^k) := by rw [id,pow_add]; ring
       _ ≤ 2^n*(3^d*3^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
       _ = 2^n*3^(d+k) := by rw [pow_add]
       _ ≤ 2^n*3^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)

private theorem evens_monotone : Monotone evens := by
  apply monotone_nat_of_le_succ
  intro n
  rw [evens]
  omega

/-- An unbounded minimum number of evens per dyadic window implies faster
    than logarithmic growth over every sufficiently long prefix. -/
theorem superlog_of_windows
    (windows : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, evens n + M ≤ evens (2*n)) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M * Nat.log 2 n ≤ evens n := by
  intro M
  obtain ⟨J,hJ⟩ := windows (2*M)
  have lower (d : ℕ) : 2*M*d ≤ evens (2^(J+d)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have big : J ≤ 2^(J+d) := by
        have h : J+d < 2^(J+d) := Nat.lt_two_pow_self
        omega
      have h := hJ (2^(J+d)) big
      rw [show J+(d+1)=J+d+1 by omega,pow_succ,Nat.mul_comm _ 2]
      calc 2*M*(d+1) = 2*M*d+2*M := by ring
           _ ≤ evens (2^(J+d))+2*M := Nat.add_le_add_right ih _
           _ ≤ _ := h
  refine ⟨2^(2*J),?_⟩
  intro n hn
  let t := Nat.log 2 n
  have ht : 2*J ≤ t := Nat.le_log_of_pow_le (by decide) hn
  have h := lower (t-J)
  rw [show J+(t-J)=t by omega] at h
  have ht2 : t ≤ 2*(t-J) := by omega
  have pos : 0 < 2^(2*J) := by positivity
  have hn0 : n ≠ 0 := by omega
  calc M*t ≤ M*(2*(t-J)) := Nat.mul_le_mul_left _ ht2
       _ = 2*M*(t-J) := by ring
       _ ≤ evens (2^t) := h
       _ ≤ evens n := evens_monotone (Nat.pow_log_le_self 2 hn0)

#print axioms scaled_window
#print axioms window_dvd
#print axioms window_first_coordinate
#print axioms evens_window_card
#print axioms weight_upper
#print axioms superlog_of_windows

end Antihydra.OrbitWindow
