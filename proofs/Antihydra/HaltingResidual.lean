import proofs.Antihydra.MahlerLagCounts
import proofs.Antihydra.AcceleratedOrbit
import proofs.Antihydra.MahlerQuarter

namespace Antihydra.HaltingResidual

open MahlerOrbit MahlerQuarter
open private bit_real from proofs.Antihydra.MahlerQuarter
open private start_even from proofs.Antihydra.AcceleratedOrbit

noncomputable def weight (n : ℕ) : ℝ := (3/2:ℝ)^(credit n 8)
noncomputable def deficit (n : ℕ) : ℝ := 9/19-weight n*f n

private theorem credit_step (n : ℕ) :
    credit (n+1) 8=credit n 8+(if evenBit n=1 then 2 else -1) := by
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with h|h <;> simp [credit,evenBit,p,h]

theorem odd_step (n : ℕ) (e : evenBit n=0) : deficit (n+1)=deficit n := by
  have h := bit_real n
  simp only [e,Nat.cast_zero] at h
  unfold deficit weight
  rw [credit_step,e,if_neg (by decide),zpow_add₀ (by norm_num : (3/2:ℝ)≠0)]
  norm_num
  linear_combination (1/3)*(3/2:ℝ)^(credit n 8)*h

theorem even_step (n : ℕ) (e : evenBit n=1) :
    deficit (n+1)=(27/8)*deficit n+(9/8)*(weight n-1) := by
  have h := bit_real n
  simp only [e,Nat.cast_one] at h
  unfold deficit weight
  rw [credit_step,if_pos e,zpow_add₀ (by norm_num : (3/2:ℝ)≠0)]
  norm_num
  linear_combination (-9/8)*(3/2:ℝ)^(credit n 8)*h

private theorem nonpos_of_safe (safe : ∀ n, ¬haltedBy n 8) (t : ℕ) : deficit t≤0 := by
  by_contra! pos
  have cap (n : ℕ) : deficit n<9/19 := by unfold deficit weight; nlinarith only [mul_pos (show 0<(3/2:ℝ)^(credit n 8) by positivity) (f_bounds n).1]
  have cn (n : ℕ) : 0≤credit n 8 := le_of_not_gt (fun a => safe n ⟨n,le_rfl,a⟩)
  have wt (n : ℕ) : 1≤weight n := one_le_zpow₀ (by norm_num) (cn n)
  have inc (j : ℕ) :
      (1+(evens (t+j):ℝ)-evens t)*deficit t≤deficit (t+j) ∧ deficit t≤deficit (t+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ,evens_step,Nat.cast_add]
      rcases bit_cases (t+j) with e|e
      · rw [e,odd_step _ e]
        simpa using ih
      · rw [e,even_step _ e]
        push_cast
        constructor <;> nlinarith only [ih.1,ih.2,wt (t+j),pos]
  obtain ⟨K,hK⟩ := exists_nat_gt ((9/19)/deficit t)
  have big : 9/19<(K:ℝ)*deficit t := (div_lt_iff₀ pos).mp hK
  let j := 3*(evens t+K)
  have ok := seed8_safe_iff_density.mp safe (t+j)
  have enough : evens t+K≤evens (t+j) := by dsimp [j] at ok ⊢; omega
  have cast : (evens t:ℝ)+K≤evens (t+j) := by exact_mod_cast enough
  have mul := mul_le_mul_of_nonneg_right cast pos.le
  nlinarith only [inc j |>.1,cap (t+j),big,mul,pos]

/-- The strict real crossing alone implies that some ordinary seed credit is
    negative; its time is not an input. -/
theorem halts_of_strict {t : ℕ} (h : weight t*f t<9/19) : ∃ n, haltedBy n 8 := by
  by_contra contrary
  have safe : ∀ n, ¬haltedBy n 8 := not_exists.mp contrary
  have q := nonpos_of_safe safe t
  unfold deficit at q
  linarith

/-- Equality cannot persist on the arithmetic orbit. Otherwise every future
    even height occurs at zero credit and the digit word repeats 100 forever. -/
theorem halts_of_le {t : ℕ} (h : weight t*f t≤9/19) : ∃ n, haltedBy n 8 := by
  by_contra contrary
  have safe : ∀ n, ¬haltedBy n 8 := not_exists.mp contrary
  have cn (n : ℕ) : 0≤credit n 8 := le_of_not_gt (fun a => safe n ⟨n,le_rfl,a⟩)
  have zero (j : ℕ) : deficit (t+j)=0 := by
    induction j with
    | zero =>
      have v := nonpos_of_safe safe t
      simp only [Nat.add_zero]
      unfold deficit at v ⊢
      linarith
    | succ j ih =>
      rw [Nat.add_succ]
      rcases bit_cases (t+j) with e|e
      · rw [odd_step _ e,ih]
      · have v := nonpos_of_safe safe (t+j+1)
        have w : 1≤weight (t+j) := one_le_zpow₀ (by norm_num) (cn _)
        rw [even_step _ e,ih] at v ⊢
        linarith
  have event {n : ℕ} (later : t≤n) (even : evenBit n=1) : credit n 8=0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le later
    have step := even_step (t+j) even
    rw [zero j,show t+j+1=t+(j+1) by omega,zero (j+1)] at step
    by_contra ne
    have pos : 0<credit (t+j) 8 := by have := cn (t+j); omega
    have more : 1<weight (t+j) := one_lt_zpow₀ (by norm_num) pos
    linarith
  let s := AcceleratedOrbit.elapsed t
  have start : evenBit s=1 := by simp [evenBit,p,s,start_even]
  have later : t≤s := AcceleratedOrbit.index_le_elapsed _
  have triple {n : ℕ} (hn : s≤n) (ev : evenBit n=1) :
      evenBit (n+1)=0 ∧ evenBit (n+2)=0 ∧ evenBit (n+3)=1 := by
    have c0 := event (later.trans hn) ev
    have c1 : credit (n+1) 8=2 := by rw [credit_step,if_pos ev,c0]; norm_num
    have b1 : evenBit (n+1)=0 := by rcases bit_cases (n+1) with b|b; exact b; have := event (by omega) b; omega
    have c2 : credit (n+2) 8=1 := by rw [show n+2=n+1+1 by omega,credit_step,b1,c1]; decide
    have b2 : evenBit (n+2)=0 := by rcases bit_cases (n+2) with b|b; exact b; have := event (by omega) b; omega
    have c3 : credit (n+3) 8=0 := by rw [show n+3=n+2+1 by omega,credit_step,b2,c2]; decide
    refine ⟨b1,b2,?_⟩
    rcases bit_cases (n+3) with b|b
    · have last := cn (n+3+1)
      rw [credit_step,b,c3] at last
      norm_num at last
    · exact b
  have roots (k : ℕ) : evenBit (s+3*k)=1 := by
    induction k with
    | zero => simpa using start
    | succ k ih => simpa only [Nat.mul_succ,Nat.add_assoc] using (triple (by omega) ih).2.2
  have pattern (j : ℕ) : evenBit (s+j)=if j%3=0 then 1 else 0 := by
    let k := j/3
    have rep : j=3*k+j%3 := by dsimp [k]; omega
    have hit := roots k
    have next := triple (by omega) hit
    have small : j%3<3 := Nat.mod_lt _ (by decide)
    interval_cases r : j%3
    · simpa [show s+j=s+3*k by omega,r] using hit
    · simpa [show s+j=s+3*k+1 by omega,r] using next.1
    · simpa [show s+j=s+3*k+2 by omega,r] using next.2.1
  obtain ⟨j,hj,mismatch⟩ := both_lag_signs (h:=3) (s:=s+16) (by decide) (by omega) false
  have same : evenBit (s+16+j)=evenBit (s+16+j+3) := by
    rw [show s+16+j=s+(16+j) by omega,show s+(16+j)+3=s+(16+j+3) by omega,pattern,pattern]
    simp
  simp [matchAt] at mismatch
  unfold evenBit p at same
  unfold p at mismatch
  omega

#print axioms halts_of_strict
#print axioms halts_of_le
end Antihydra.HaltingResidual
