import proofs.Antihydra.MahlerEnergyModel

namespace Antihydra.MahlerOrbit

open Finset
open private height_floor from proofs.Antihydra.Proof
open private abs_pair from proofs.Antihydra.MahlerEnergyDigits

private theorem height_strict : StrictMono (fun n => height n 8) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (height_floor n).1
  change height n 8 < 3*height n 8/2
  omega

/-- At a match the difference register multiplies by 3/2; at an opposite
    pair the translated sum register does. -/
private def reg (wantMatch : Bool) (h n : ℕ) : ℕ :=
  if wantMatch then height (n+h) 8 + height n 8 - 1 else height (n+h) 8 - height n 8

def matchAt (h n : ℕ) : Bool := decide (p n = p (n+h))

private theorem homogeneous {wantMatch : Bool} {h n : ℕ} (nohit : matchAt h n ≠ wantMatch) :
    2*reg wantMatch h (n+1) = 3*reg wantMatch h n := by
  have le := height_strict.monotone (show n ≤ n+h by omega)
  change height n 8 ≤ height (n+h) 8 at le
  have a := (height_floor n).1
  have b := (height_floor (n+h)).1
  have eq1 (t : ℕ) : 2*(3*height t 8/2) + height t 8%2 = 3*height t 8 := by omega
  have ea := eq1 n
  have eb := eq1 (n+h)
  have ae := Nat.mod_two_eq_zero_or_one (height n 8)
  have be := Nat.mod_two_eq_zero_or_one (height (n+h) 8)
  cases wantMatch <;> simp [matchAt,p] at nohit <;>
    simp only [reg,Bool.false_eq_true,if_false,if_true,show n+1+h=n+h+1 by omega,height] <;>
    rcases ae with ae | ae <;> rcases be with be | be <;> omega

private theorem reg_positive (want : Bool) {h : ℕ} (hh : 0 < h) (n : ℕ) : 0 < reg want h n := by
  have H := height_strict (show n < n+h by omega)
  change height n 8 < height (n+h) 8 at H
  have b := (height_floor n).1
  cases want <;> simp [reg] <;> omega

private theorem separation (want : Bool) {h : ℕ} (hh : 0 < h) (n r : ℕ)
    (absent : ∀ j < r, matchAt h (n+j) ≠ want) :
    2^r ≤ 2*height (n+h) 8 := by
  have eq : 2^r*reg want h (n+r) = 3^r*reg want h n := by
    induction r with
    | zero => simp
    | succ r ih =>
      have old := ih (fun j hj => absent j (by omega))
      have last := homogeneous (absent r (by omega))
      rw [←Nat.add_assoc]
      calc _ = 2^r*(2*reg want h ((n+r)+1)) := by rw [pow_succ]; ring
           _ = 3*(2^r*reg want h (n+r)) := by rw [last]; ring
           _ = _ := by rw [old,pow_succ]; ring
  have co := ((by decide : Nat.Coprime 2 3).pow_left r).pow_right r
  have dvd : 2^r ∣ reg want h n := co.dvd_of_dvd_mul_left ⟨_,eq.symm⟩
  have lb := Nat.le_of_dvd (reg_positive want hh n) dvd
  have le := height_strict.monotone (show n ≤ n+h by omega)
  change height n 8 ≤ height (n+h) 8 at le
  cases want <;> simp [reg] at lb <;> omega

private theorem exp_separation (h s : ℕ) (large : 2*h+10 ≤ s) :
    16*3^(s+h) < 2^(s+h)*2^s := by
  have first (h : ℕ) : 16*3^((2*h+10)+h) < 2^((2*h+10)+h)*2^(2*h+10) := by
    induction h with
    | zero => norm_num
    | succ h ih =>
      rw [show 2*(h+1)+10+(h+1)=(2*h+10+h)+3 by omega,
        show 2*(h+1)+10=(2*h+10)+2 by omega,
        pow_add (3:ℕ) _ 3,pow_add (2:ℕ) _ 3,pow_add (2:ℕ) _ 2]
      simp only [pow_add (2:ℕ) (2*h+10) 2]
      norm_num
      nlinarith only [ih,show 0 ≤ 2^(2*h+10+h)*2^(2*h+10) by positivity]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction j with
  | zero => simpa using first h
  | succ j ih =>
    rw [show 2*h+10+(j+1)+h=(2*h+10+j+h)+1 by omega,
      show 2*h+10+(j+1)=(2*h+10+j)+1 by omega,pow_succ,pow_succ,pow_succ]
    nlinarith only [ih,show 0 ≤ 2^(2*h+10+j+h)*2^(2*h+10+j) by positivity]

/-- Every dyadic window of start s ≥ 2h+10 contains both possible signs
    of the lag-h parity correlation. No distribution assumption is used. -/
theorem both_lag_signs {h s : ℕ} (hh : 0 < h) (large : 2*h+10 ≤ s) (want : Bool) :
    ∃ j < s, matchAt h (s+j) = want := by
  by_contra! absent
  have bound := separation want hh s s absent
  have hi := (height_floor (s+h)).2
  have mul := Nat.mul_le_mul_left (2^(s+h)) bound
  have exp := exp_separation h s large
  nlinarith only [mul,hi,exp]

def lagCount (want : Bool) (h N : ℕ) : ℕ :=
  ((range N).filter (fun n => matchAt h n = want)).card

private theorem lagCount_mono (want : Bool) (h : ℕ) : Monotone (lagCount want h) := by
  intro a b hab
  apply card_le_card
  exact filter_subset_filter _ (range_mono hab)

private theorem count_add (want : Bool) {h s : ℕ} (hh : 0<h) (large : 2*h+10 ≤ s) :
    lagCount want h s+1 ≤ lagCount want h (s+s) := by
  obtain ⟨j,hj,hit⟩ := both_lag_signs hh large want
  have ins : insert (s+j) ((range s).filter (fun n => matchAt h n = want)) ⊆
      (range (s+s)).filter (fun n => matchAt h n = want) := by
    intro t ht
    rcases mem_insert.mp ht with rfl | inside
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),hit⟩
    · obtain ⟨u,v⟩ := mem_filter.mp inside
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp u; omega),v⟩
  have no : s+j ∉ (range s).filter (fun n => matchAt h n = want) := by simp
  simpa [lagCount,card_insert_of_not_mem no] using card_le_card ins

/-- Explicit count of both signs from any eligible checkpoint. -/
theorem lag_count_growth {h s N k : ℕ} (hh : 0<h) (large : 2*h+10 ≤ s)
    (size : s*2^k ≤ N) (want : Bool) :
    lagCount want h s+k ≤ lagCount want h N := by
  have each (i : ℕ) : lagCount want h s+i ≤ lagCount want h (s*2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have l : s ≤ s*2^i := Nat.le_mul_of_pos_right _ (by positivity)
      have next := count_add want hh (large.trans l)
      rw [pow_succ,←Nat.mul_assoc,Nat.mul_two]
      omega
  exact (each k).trans (lagCount_mono want h size)

private theorem lagCount_succ (want : Bool) (h n : ℕ) :
    lagCount want h (n+1) = lagCount want h n +
      if matchAt h n = want then 1 else 0 := by
  classical
  by_cases H : matchAt h n = want <;> simp [lagCount,range_succ,H,filter_insert]

private theorem pair_sign (h n : ℕ) :
    signDigit n*signDigit (n+h) = if matchAt h n then 1 else -1 := by
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (height (n+h) 8) with b | b <;>
      norm_num [signDigit,matchAt,p,a,b]

theorem correlation_counts (N h : ℕ) :
    bitCorrelation N 0 h = 2*(lagCount true h N:ℤ)-N ∧
    bitCorrelation N 0 h = N-2*(lagCount false h N:ℤ) := by
  induction N with
  | zero => simp [lagCount,bitCorrelation]
  | succ N ih =>
    have sh : bitCorrelation (N+1) 0 h = bitCorrelation N 0 h +
        (if matchAt h N then 1 else -1) := by
      simp [bitCorrelation,sum_range_succ,pair_sign]
    rw [sh,lagCount_succ,lagCount_succ]
    cases H : matchAt h N <;> simp [H] <;> omega

/-- Both sides of an empirical autocorrelation have an effective gap from
    the extreme values ±N. The constant terms retain the starting counts. -/
theorem correlation_envelope {h s N k : ℕ} (hh : 0<h) (large : 2*h+10 ≤ s)
    (size : s*2^k ≤ N) :
    2*((lagCount true h s:ℤ)+k)-N ≤ bitCorrelation N 0 h ∧
    bitCorrelation N 0 h ≤ N-2*((lagCount false h s:ℤ)+k) := by
  have a := lag_count_growth hh large size true
  have b := lag_count_growth hh large size false
  have c := correlation_counts N h
  omega

/-- For this exact initial segment, lag six has 65 matches and 63 mismatches. -/
theorem six_envelope {N k : ℕ} (size : 128*2^k ≤ N) :
    130+2*(k:ℤ)-N ≤ bitCorrelation N 0 6 ∧
      bitCorrelation N 0 6 ≤ N-126-2*k := by
  have hc := correlation_envelope (h:=6) (s:=128) (by decide) (by decide) size
  have a : lagCount true 6 128 = 65 := by decide +kernel
  have b : lagCount false 6 128 = 63 := by decide +kernel
  rw [a,b] at hc
  omega

private theorem pair_step_signed (h n : ℕ) : 3*pair h n - 2*pair h (n+1) =
    ((signDigit n:ℝ)+(signDigit (n+h):ℝ))/2 := by
  simp only [pair,signDigit,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  rw [show n+1+h=n+h+1 by omega]
  linarith [digit_fract n,digit_fract (n+h)]

private theorem pair_sq_cap (h n : ℕ) : (pair h n)^2 ≤ 1 := by
  have H := abs_le.mp (abs_pair n h)
  nlinarith [mul_nonneg (sub_nonneg.mpr H.2) (show 0 ≤ pair h n+1 by linarith [H.1])]

private theorem step_vars (h n : ℕ) :
    (3*pair h n-2*pair h (n+1))^2 = if matchAt h n then 1 else 0 := by
  rw [pair_step_signed]
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (height (n+h) 8) with b | b <;>
      norm_num [signDigit,matchAt,p,a,b]

/-- Effective estimates between the actual real-place energy and each of
    the two lag signs, with all endpoint corrections retained. -/
theorem observed_energy (N h : ℕ) :
    (lagCount true h N:ℝ) ≤ 25*pairEnergy N h + 10*((pair h N)^2-(pair h 0)^2) ∧
    9*pairEnergy N h ≤ 9*N-5*(lagCount false h N:ℝ) := by
  induction N with
  | zero => simp [lagCount,pairEnergy]
  | succ N ih =>
    have H := step_vars h N
    have cap := pair_sq_cap h N
    have next := pair_sq_cap h (N+1)
    have add : pairEnergy (N+1) h = pairEnergy N h+(pair h N)^2 := by
      simp [pairEnergy,sum_range_succ]
    rw [add,lagCount_succ,lagCount_succ]
    cases M : matchAt h N
    · simp only [M,Bool.false_eq_true,if_false] at H
      simp [M]
      have zero : 3*pair h N-2*pair h (N+1)=0 := by nlinarith only [H]
      have mult := congrArg (fun a : ℝ => a^2)
        (show 3*pair h N=2*pair h (N+1) by linarith)
      change (3*pair h N)^2 = (2*pair h (N+1))^2 at mult
      constructor
      · nlinarith only [ih.1,sq_nonneg (pair h N),sq_nonneg (pair h (N+1))]
      · nlinarith only [ih.2,mult,next]
    · simp only [M,if_true] at H
      simp [M]
      constructor <;> nlinarith only [ih.1,ih.2,H,cap,sq_nonneg (pair h N+pair h (N+1))]

/-- Unconditional logarithmic gaps on both sides of the actual lag-six energy. -/
theorem six_energy_envelope {N k : ℕ} (size : 128*2^k ≤ N) :
    55+(k:ℝ) ≤ 25*pairEnergy N 6 ∧
    9*pairEnergy N 6 ≤ 9*N-315-5*k := by
  have a := lag_count_growth (h:=6) (s:=128) (by decide) (by decide) size true
  have b := lag_count_growth (h:=6) (s:=128) (by decide) (by decide) size false
  have ma : lagCount true 6 128 = 65 := by decide +kernel
  have mb : lagCount false 6 128 = 63 := by decide +kernel
  rw [ma] at a
  rw [mb] at b
  have ar : 65+(k:ℝ) ≤ lagCount true 6 N := by exact_mod_cast a
  have br : 63+(k:ℝ) ≤ lagCount false 6 N := by exact_mod_cast b
  have H := observed_energy N 6
  constructor <;> linarith [H.1,H.2,pair_sq_cap 6 N,sq_nonneg (pair 6 0)]

#print axioms six_energy_envelope

#print axioms six_envelope

#print axioms both_lag_signs
#print axioms lag_count_growth

end Antihydra.MahlerOrbit
