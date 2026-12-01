import proofs.Antihydra.MahlerQuarter
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Antihydra.CheckpointDefects

open Finset MahlerQuarter

/-- Signed error of the actual even-height digit against an odd run of
length a followed by an even run. -/
def coefficient (s a i : ℕ) : ℤ :=
  (evenBit (s+i) : ℤ) - if i<a then 0 else 1

/-- Cleared difference between the observed endpoint and the endpoint of
the prescribed odd-then-even template. -/
def residual (s a b : ℕ) : ℤ :=
  (2:ℤ)^(a+b)*(height (s+(a+b)) 8 : ℤ) -
  3^(a+b)*((height s 8 : ℤ)-1) - 2^a*3^b

private def fold (z : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 3*fold z n+2^n*z n

private theorem fold_sum (z : ℕ → ℤ) (n : ℕ) :
    fold z n=∑ i ∈ range n,(2:ℤ)^i*3^(n-1-i)*z i := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold,ih,sum_range_succ,Finset.mul_sum]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [show n-i=(n-1-i)+1 by omega,pow_succ]
    ring

private theorem height_step (n : ℕ) :
    2*(height (n+1) 8:ℤ)=3*(height n 8:ℤ)-1+(evenBit n:ℤ) := by
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with h|h <;>
    simp only [evenBit,MahlerOrbit.p,h,height] <;> omega

private theorem odd_part (s a n : ℕ) (le : n≤a) :
    fold (coefficient s a) n=(2:ℤ)^n*((height (s+n) 8:ℤ)-1)-
      3^n*((height s 8:ℤ)-1) := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold,ih (by omega),coefficient,if_pos (show n<a by omega),sub_zero,
      show s+(n+1)=s+n+1 by omega,pow_succ,pow_succ]
    linear_combination -(2:ℤ)^n*height_step (s+n)

private theorem residual_fold (s a b : ℕ) :
    residual s a b=fold (coefficient s a) (a+b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero,residual,pow_zero,mul_one]
    rw [odd_part s a a le_rfl]
    ring
  | succ b ih =>
    change residual s a (b+1)=3*fold (coefficient s a) (a+b)+2^(a+b)*coefficient s a (a+b)
    rw [←ih]
    simp only [residual,coefficient,if_neg (show ¬a+b<a by omega),
      show a+(b+1)=a+b+1 by omega,show s+(a+b+1)=s+(a+b)+1 by omega,pow_succ]
    linear_combination (2:ℤ)^(a+b)*height_step (s+(a+b))

/-- Every mismatched even before the split contributes its positive
2,3-weight; every mismatched odd after the split contributes its negative. -/
theorem signed_identity (s a b : ℕ) :
    residual s a b=∑ i ∈ range (a+b),(2:ℤ)^i*3^(a+b-1-i)*coefficient s a i := by
  rw [residual_fold,fold_sum]

private theorem unit_defect {s a i : ℕ} (d : coefficient s a i≠0) :
    coefficient s a i=1 ∨ coefficient s a i= -1 := by
  rcases bit_cases (s+i) with h|h <;>
    by_cases lt : i<a <;> simp [coefficient,h,lt] at d ⊢

private theorem fold_zero {z : ℕ → ℤ} {n : ℕ} (none : ∀ i<n, z i=0) :
    fold z n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fold,ih (fun i hi => none i (by omega)),none n (by omega)]

private theorem odd_factor {z : ℕ → ℤ} {i : ℕ}
    (first : ∀ j < i, z j=0) (unit : z i=1 ∨ z i= -1) (k : ℕ) :
    ∃ u : ℤ, fold z (i+1+k)=(2:ℤ)^i*(2*u+1) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,fold,fold_zero first, mul_zero,zero_add]
    rcases unit with pos|neg
    · exact ⟨0,by rw [pos]; ring⟩
    · exact ⟨-1,by rw [neg]; ring⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨3*u+1+2^k*z (i+1+k),?_⟩
    rw [Nat.add_succ,fold,hu,pow_add,pow_succ]
    ring

/-- The first defect is located by a binary valuation of the single signed
endpoint residual, irrespective of the number or signs of later defects. -/
theorem first_defect {s a b i : ℕ} (lt : i<a+b)
    (first : ∀ j < i, coefficient s a j=0) (hit : coefficient s a i≠0) :
    residual s a b≠0 ∧ padicValInt 2 (residual s a b)=i := by
  obtain ⟨u,form⟩ := odd_factor first (unit_defect hit) (a+b-(i+1))
  rw [show i+1+(a+b-(i+1))=a+b by omega,←residual_fold] at form
  have odd : ¬(2:ℤ)∣2*u+1 := by omega
  have nz : 2*u+1≠0 := by omega
  have vp : padicValInt 2 ((2:ℤ)^i)=i := by
    change padicValNat 2 (((2:ℤ)^i).natAbs)=i
    simp [Int.natAbs_pow,padicValNat.prime_pow]
  rw [form]
  exact ⟨mul_ne_zero (by positivity) nz,by rw [padicValInt.mul (by positivity) nz,vp,
    padicValInt.eq_zero_of_not_dvd (p:=2) odd,Nat.add_zero]⟩

private theorem trailing_zeros (z : ℕ → ℤ) (i k : ℕ)
    (none : ∀ j < k, z (i+1+j)=0) :
    fold z (i+1+k)=(3:ℤ)^k*fold z (i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change 3*fold z (i+1+k)+2^(i+1+k)*z (i+1+k)=_
    rw [none k (by omega),ih (fun j hj => none j (by omega)),pow_succ]
    ring

/-- The ternary valuation counts all matching digits after the last defect. -/
theorem last_defect {s a b i : ℕ} (lt : i<a+b)
    (last : ∀ j, i<j → j<a+b → coefficient s a j=0) (hit : coefficient s a i≠0) :
    residual s a b≠0 ∧ padicValInt 3 (residual s a b)=a+b-1-i := by
  let k := a+b-1-i
  have eq : i+1+k=a+b := by dsimp [k]; omega
  have ww := trailing_zeros (coefficient s a) i k (fun j hj => last _ (by omega) (by omega))
  rw [eq,← residual_fold] at ww
  have unit : ¬(3:ℤ)∣(2:ℤ)^i := by
    intro h
    have hn : (3:ℕ)∣(2:ℕ)^i := by exact_mod_cast h
    have absurd := Nat.prime_three.dvd_of_dvd_pow hn
    norm_num at absurd
  have odd : ¬(3:ℤ)∣fold (coefficient s a) (i+1) := by
    rw [fold]
    rcases unit_defect hit with pos|neg
    · rw [pos,mul_one]
      omega
    · rw [neg,mul_neg,mul_one]
      omega
  have nz : fold (coefficient s a) (i+1)≠0 := fun h => odd (by rw [h]; exact dvd_zero _)
  have vp : padicValInt 3 ((3:ℤ)^k)=k := by
    change padicValNat 3 (((3:ℤ)^k).natAbs)=k
    simp [Int.natAbs_pow,padicValNat.prime_pow]
  rw [ww]
  exact ⟨mul_ne_zero (by positivity) nz,by rw [padicValInt.mul (by positivity) nz,vp,
    padicValInt.eq_zero_of_not_dvd (p:=3) odd,Nat.add_zero]⟩

/-- Cancellation never makes a nonempty family of signed defects disappear. -/
theorem zero_iff (s a b : ℕ) :
    residual s a b=0 ↔ ∀ i<a+b, coefficient s a i=0 := by
  constructor
  · intro z i lt
    by_contra mismatch
    classical
    let ex : ∃ j, coefficient s a j≠0 := ⟨i,mismatch⟩
    have minimal : Nat.find ex ≤ i := Nat.find_min' ex mismatch
    have clean (j : ℕ) (hj : j<Nat.find ex) : coefficient s a j=0 :=
      Classical.not_not.mp (Nat.find_min ex hj)
    exact (first_defect (lt_of_le_of_lt minimal lt) clean (Nat.find_spec ex)).1 z
  · intro clean
    rw [residual_fold,fold_zero clean]

#print axioms zero_iff
#print axioms last_defect
#print axioms signed_identity
#print axioms first_defect

end Antihydra.CheckpointDefects
