import proofs.Antihydra.MahlerTernaryGate
import proofs.Antihydra.MahlerHaltingSeed

namespace Antihydra.MahlerTernaryGate

open MahlerOrbit MahlerQuarter HaltingResidual
open private bit_real from proofs.Antihydra.MahlerQuarter

/-- The first sampled observation is smaller than three halves. -/
theorem initial_upper : gate 1<3/2 := by
  have p := (f_bounds 1).2
  norm_num [gate,evenBit,MahlerOrbit.p,weight,credit,height]
  linarith

/-- The bank floor and the uncorrected residual floor certify the same
strict lower bound for every later sampled corrected residual. -/
theorem later_lower {t : ℕ} (phase : t%3=1) (floor : 4≤credit t 8)
    (observed : 27/16<weight t*f t) : 27/16<gate t := by
  rcases bit_cases t with e|e
  · simpa only [gate,e,pow_zero,one_mul] using observed
  · have form := credit_eq_evens t
    have bank : 5≤credit t 8 := by omega
    have b := bit_real t
    rw [e,Nat.cast_one] at b
    have p := (f_bounds (t+1)).1
    have w : 243/32≤weight t := calc
      (243/32:ℝ) = (3/2:ℝ)^(5:ℤ) := by norm_num
      _ ≤ weight t := zpow_le_zpow_right₀ (by norm_num) bank
    have prod := mul_le_mul_of_nonneg_right w (f_bounds t).1.le
    simp only [gate,e,pow_one]
    linarith

/-- Time one is the unique minimum of the sampled observable through the
million-round, kernel-audited integer prefix. -/
theorem unique_minimum_million {t : ℕ} (later : 1<t) (within : t≤1048576)
    (phase : t%3=1) : gate 1<gate t := by
  have lo := later_lower phase (MahlerHaltingSeed.bank_floor_million t (by omega) within)
    (MahlerHaltingSeed.minimum_million.2 t later.le within)
  linarith [initial_upper]

#print axioms initial_upper
#print axioms later_lower
#print axioms unique_minimum_million

end Antihydra.MahlerTernaryGate
