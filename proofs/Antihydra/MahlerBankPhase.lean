import proofs.Antihydra.MahlerNextEven
import proofs.Antihydra.HaltingDyadic

namespace Antihydra.MahlerBankPhase

open MahlerOrbit MahlerQuarter HaltingResidual MahlerNextEven
open private bit_real from proofs.Antihydra.MahlerQuarter

/-- The least possible credit at time n which is at least the specified bank. -/
def phase (n : ℕ) (a : ℤ) : ℤ := a+((-(n:ℤ)-a)%3)

noncomputable def upper (n : ℕ) (a : ℤ) : ℝ := (3/2:ℝ)^(phase n a)/3
noncomputable def lower (n : ℕ) (a : ℤ) : ℝ := (8/27)*(3/2:ℝ)^(phase n a)

private theorem gap_positive (n : ℕ) (a : ℤ) : lower n a<upper n a := by
  have positive : 0<(3/2:ℝ)^(phase n a) := by positivity
  unfold upper lower
  linarith

/-- At an actual even height, the possible residuals for a credit below
the requested bank and a credit at or above it are separated by a gap. -/
theorem even_bands {n : ℕ} (hit : evenBit n=1) (a : ℤ) :
    (credit n 8<a ∧ weight n*f n<lower n a) ∨
    (a≤credit n 8 ∧ upper n a<weight n*f n) := by
  have bit := bit_real n
  rw [hit,Nat.cast_one] at bit
  have posnext := (f_bounds (n+1)).1
  have small : 1/3<f n := by linarith
  have posw : 0<weight n := by unfold weight; positivity
  by_cases short : credit n 8<a
  · left
    refine ⟨short,?_⟩
    have bank : credit n 8≤phase n a+(-3) := by
      rw [credit_eq_evens] at short ⊢
      unfold phase
      omega
    have maxw : weight n≤(3/2:ℝ)^(phase n a+(-3)) :=
      zpow_le_zpow_right₀ (by norm_num) bank
    have power : (3/2:ℝ)^(phase n a+(-3))=lower n a := by
      rw [zpow_add₀ (by norm_num : (3/2:ℝ)≠0)]
      unfold lower
      norm_num
      ring
    have strict := mul_lt_mul_of_pos_left (f_bounds n).2 posw
    rw [mul_one] at strict
    exact strict.trans_le (maxw.trans_eq power)
  · right
    refine ⟨by omega,?_⟩
    have bank : phase n a≤credit n 8 := by
      rw [credit_eq_evens] at short ⊢
      unfold phase
      omega
    have w : (3/2:ℝ)^(phase n a)≤weight n := zpow_le_zpow_right₀ (by norm_num) bank
    have step := mul_lt_mul_of_pos_left small posw
    unfold upper
    linarith

/-- A threshold anywhere in the closed gap recovers the credit comparison
at the very next genuine even height. -/
theorem next_below_iff {t : ℕ} {a : ℤ} {z : ℝ}
    (lo : lower (nextEven t) a≤z) (hi : z≤upper (nextEven t) a) :
    credit (nextEven t) 8<a ↔ weight t*f t≤z := by
  rcases even_bands (next_hit t) a with ⟨c,q⟩|⟨c,q⟩ <;>
    rw [residual_next] at q
  · exact ⟨fun _ => q.le.trans lo,fun _ => c⟩
  · exact ⟨fun h => (not_lt_of_ge c h).elim,fun h => (not_lt_of_ge (h.trans hi) q).elim⟩

/-- An original-Mahler-residual test with an explicit finite negative round. -/
theorem exact_deadline {t : ℕ} :
    weight t*f t≤upper (nextEven t) 0 ↔ credit (nextEven t) 8<0 :=
  (next_below_iff (gap_positive _ _).le le_rfl).symm

/-- Halting is equivalent to crossing the phase-dependent threshold at
an even height. Its threshold depends only on the ordinary time modulo three. -/
theorem halts_iff_even_crossing : (∃ n, haltedBy n 8) ↔
    ∃ n, evenBit n=1 ∧ weight n*f n≤upper n 0 := by
  constructor
  · rintro ⟨_,t,_,bad⟩
    have at_even : credit (nextEven t) 8<0 := by rw [credit_next]; omega
    obtain ⟨_,q⟩|⟨c,_⟩ := even_bands (next_hit t) 0
    · exact ⟨nextEven t,next_hit t,q.le.trans (gap_positive _ _).le⟩
    · omega
  · rintro ⟨n,one,cut⟩
    obtain ⟨bad,_⟩|⟨_,q⟩ := even_bands one 0
    · exact ⟨n,n,le_rfl,bad⟩
    · exact (not_lt_of_ge cut q).elim

/-- A crossing at credit two can always be chosen before first failure. -/
theorem halts_iff_credit_two_crossing : (∃ n, haltedBy n 8) ↔
    ∃ t, credit t 8=2 ∧ weight t*f t≤upper (nextEven t) 0 := by
  constructor
  · intro halt
    obtain ⟨t,bank,z0,z1,z2⟩ := HaltingDyadic.terminal_three halt
    have len : 3≤gap t := by
      have hit := next_hit t
      by_contra! smaller
      have opts : gap t=0 ∨ gap t=1 ∨ gap t=2 := by omega
      rcases opts with k|k|k <;> simp [nextEven,k,z0,z1,z2] at hit
    refine ⟨t,bank,exact_deadline.mpr ?_⟩
    rw [credit_next,bank]
    omega
  · rintro ⟨t,_,cut⟩
    exact ⟨nextEven t,nextEven t,le_rfl,exact_deadline.mp cut⟩

theorem zero_bank_table (n : ℕ) :
    (n%3=0 → upper n 0=1/3) ∧ (n%3=1 → upper n 0=3/4) ∧
    (n%3=2 → upper n 0=1/2) := by
  have nz0 (h : n%3=0) : phase n 0=0 := by unfold phase; omega
  have nz1 (h : n%3=1) : phase n 0=2 := by unfold phase; omega
  have nz2 (h : n%3=2) : phase n 0=1 := by unfold phase; omega
  exact ⟨fun h => by norm_num [upper,nz0 h],fun h => by norm_num [upper,nz1 h],
    fun h => by norm_num [upper,nz2 h]⟩

#print axioms even_bands
#print axioms next_below_iff
#print axioms exact_deadline
#print axioms halts_iff_even_crossing
#print axioms halts_iff_credit_two_crossing

end Antihydra.MahlerBankPhase
