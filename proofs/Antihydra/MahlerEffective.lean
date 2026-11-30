import proofs.Antihydra.MahlerOrbit
import proofs.Antihydra.SeedMillion
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Antihydra.MahlerOrbit

open Finset
open private height_floor from proofs.Antihydra.Proof

/-- An orbit endpoint computes xi with a certified error shorter than (2/3)^n. -/
theorem xi_enclosure (n : ℕ) :
    ((height n 8:ℝ)-1)*(2/3:ℝ)^n < xi ∧ xi < (height n 8:ℝ)*(2/3:ℝ)^n := by
  have eq : ((height n 8:ℝ)-d n)*(2/3:ℝ)^n = xi := by
    rw [←geometric_representation,mul_assoc,←mul_pow]
    norm_num
  rw [←eq]
  obtain ⟨hl,hu⟩ := d_bounds n
  exact ⟨mul_lt_mul_of_pos_right (by linarith) (by positivity),
    mul_lt_mul_of_pos_right (by linarith) (by positivity)⟩

theorem seed_fraction_enclosure :
    (864177262056:ℝ)/10^12 < f 0 ∧ f 0 < (864177262057:ℝ)/10^12 := by
  have value : height 128 8 = 272479888719138549927546 := by decide +kernel
  have hb := xi_enclosure 128
  rw [value] at hb
  norm_num at hb
  have id : f 0 = xi-7 := by rw [fract_eq,xi]; ring
  rw [id]
  constructor <;> linarith [hb.1,hb.2]

/-- The multiplicative factor in the exact endpoint bound for an odd run. -/
noncomputable def growth : ℝ := Real.log 3 / Real.log 2

private theorem growth_bound : 11/7 ≤ growth := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^11) (by norm_num : (2:ℝ)^11 ≤ 3^7)
  rw [Real.log_pow,Real.log_pow] at h
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  norm_num at h
  linarith

private theorem odd_endpoint (s r : ℕ) (odd : ∀ j < r, height (s+j) 8 % 2 = 1) :
    ((s+r:ℕ):ℝ) < growth*s+3 := by
  have eq := odd_block_scale s r odd
  have co := ((by decide : Nat.Coprime 2 3).pow_left r).pow_right r
  have hd : 2^r ∣ height s 8 - 1 := co.dvd_of_dvd_mul_left ⟨_,eq.symm⟩
  obtain ⟨lo,hi⟩ := height_floor s
  have hle := Nat.le_of_dvd (show 0 < height s 8-1 by omega) hd
  have e : 2^(s+r) < 3^s*8 := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_left (show 2^r < height s 8 by omega) (by positivity)).trans_le hi
  have l := Real.log_lt_log (by positivity : (0:ℝ)<2^(s+r))
    (by exact_mod_cast e : (2:ℝ)^(s+r) < 3^s*8)
  have l8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  rw [Real.log_pow,Real.log_mul (by positivity) (by norm_num),Real.log_pow,l8] at l
  unfold growth
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply (mul_lt_mul_right lp).mp
  calc ((s+r:ℕ):ℝ)*Real.log 2 < (s:ℝ)*Real.log 3+3*Real.log 2 := l
       _ = (Real.log 3/Real.log 2*s+3)*Real.log 2 := by field_simp; ring

private noncomputable def deadline (s : ℕ) : ℕ := ⌈growth*s+3⌉₊

private theorem deadline_enlarges (s : ℕ) : s ≤ deadline s := by
  have h := Nat.le_ceil (growth*s+3)
  have g : 1 ≤ growth := by linarith [growth_bound]
  have m := mul_le_mul_of_nonneg_right g (show (0:ℝ) ≤ s by positivity)
  change s ≤ ⌈growth*s+3⌉₊
  exact_mod_cast (show (s:ℝ) ≤ (⌈growth*s+3⌉₊:ℝ) by linarith)

private theorem one_new_even (s : ℕ) : evens s+1 ≤ evens (deadline s) := by
  let r := deadline s-s
  have end_eq : s+r = deadline s := by dsimp [r]; have := deadline_enlarges s; omega
  have found : ∃ j < r, height (s+j) 8 % 2 = 0 := by
    by_contra! no
    have h := odd_endpoint s r (fun j hj => by have := no j hj; omega)
    rw [end_eq] at h
    exact (not_lt_of_ge (Nat.le_ceil (growth*s+3))) h
  obtain ⟨j,hj,he⟩ := found
  have nonempty : ((range r).filter (fun i => height (s+i) 8 % 2 = 0)).Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,he⟩⟩
  rw [←end_eq,OrbitWindow.evens_window_card]
  exact Nat.add_le_add_left (card_pos.mpr nonempty) _

private theorem deadline_upper (s : ℕ) :
    (deadline s:ℝ)+7 ≤ growth*((s:ℝ)+7) := by
  have gp : 0 ≤ growth := by linarith [growth_bound]
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ growth*s+3)
  unfold deadline
  linarith [growth_bound]

private theorem evens_mono : Monotone evens := by
  apply monotone_nat_of_le_succ
  intro n
  rw [evens]
  omega

/-- A numerical checkpoint at M gains at least k additional even terms
    as soon as (N+7)/(M+7) reaches (log_2 3)^k. -/
theorem checkpoint_growth {M N k : ℕ} (size : ((M:ℝ)+7)*growth^k ≤ (N:ℝ)+7) :
    evens M+k ≤ evens N := by
  let t (i : ℕ) := deadline^[i] M
  have count (i) : evens M+i ≤ evens (t i) := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have h := one_new_even (t i)
      change evens M+(i+1) ≤ evens (deadline^[i+1] M)
      rw [Function.iterate_succ_apply']
      exact (Nat.add_le_add_right ih 1).trans h
  have bound (i) : (t i:ℝ)+7 ≤ ((M:ℝ)+7)*growth^i := by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have gp : 0 ≤ growth := by linarith [growth_bound]
      calc (t (i+1):ℝ)+7 = (deadline (t i):ℝ)+7 := by simp [t,Function.iterate_succ_apply']
           _ ≤ growth*((t i:ℝ)+7) := deadline_upper _
           _ ≤ growth*(((M:ℝ)+7)*growth^i) := mul_le_mul_of_nonneg_left ih gp
           _ = _ := by rw [pow_succ]; ring
  have h := (bound k).trans size
  have tk : t k ≤ N := by exact_mod_cast (show (t k:ℝ) ≤ N by linarith)
  exact (count k).trans (evens_mono tk)

/-- Every starting checkpoint gives an effective bound for the seed's
    fractional-part sum. M=0 covers all positive prefixes. -/
theorem effective_from_checkpoint {M N k : ℕ} (size : ((M:ℝ)+7)*growth^k ≤ (N:ℝ)+7) :
    (evens M:ℝ)+k-(1728354524114:ℝ)/10^12 < ∑ j ∈ range N, f j := by
  have countR : (evens M:ℝ)+(k:ℝ) ≤ (evens N:ℝ) := by exact_mod_cast checkpoint_growth size
  have pos : 0 < f N := by rw [fract_eq]; linarith [(d_bounds N).2]
  linarith [even_sum N,seed_fraction_enclosure.2]

/-- Effective all-N lower bound for the fractional-part sum on this seed.
    The constant retains the verified million-round count and 12 digits
    of the initial fractional part. -/
theorem effective_sum {N k : ℕ} (size : (1048583:ℝ)*growth^k ≤ (N:ℝ)+7) :
    (523718271645475886:ℝ)/10^12+k < ∑ j ∈ range N, f j := by
  have h := effective_from_checkpoint (M:=1048576) (N:=N) (k:=k) (by norm_num; exact size)
  rw [SeedMillion.even_count] at h
  linarith


#print axioms checkpoint_growth
#print axioms effective_sum

end Antihydra.MahlerOrbit
