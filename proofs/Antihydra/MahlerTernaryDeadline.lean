import proofs.Antihydra.MahlerTernaryGate
import proofs.Antihydra.MahlerHaltingPlateau

namespace Antihydra.MahlerTernaryGate

open MahlerOrbit MahlerQuarter HaltingResidual MahlerHaltingPlateau
open private bit_real from proofs.Antihydra.MahlerQuarter
open private credit_step from proofs.Antihydra.HaltingResidual

private theorem zero_of_small {s : ℕ} (small : f s≤1/3) : evenBit s=0 := by
  rcases bit_cases s with z|o
  · exact z
  · have eq := bit_real s
    rw [o,Nat.cast_one] at eq
    linarith [(f_bounds (s+1)).1]

/-- Below four ninths, a zero-credit state either fails on its first digit
or follows the entire neutral triple with its exact residual update. -/
private theorem triple_or_drop {s : ℕ} (bank : credit s 8=0) (small : f s≤4/9) :
    credit (s+1) 8 = -1 ∨
      (credit (s+3) 8=0 ∧ f (s+3)=(27/8)*(f s-1/3)) := by
  rcases bit_cases s with z|o
  · left
    rw [credit_step,z,bank]
    decide
  · right
    have d0 := bit_real s
    have d1 := bit_real (s+1)
    have d2 := bit_real (s+2)
    rw [o,Nat.cast_one] at d0
    have first : evenBit (s+1)=0 := zero_of_small (by linarith)
    rw [first,Nat.cast_zero] at d1
    have second : evenBit (s+2)=0 := zero_of_small (by linarith)
    rw [second,Nat.cast_zero] at d2
    constructor
    · rw [show s+3=s+2+1 by omega,credit_step,second,show s+2=s+1+1 by omega,
        credit_step,first,credit_step,o,bank]
      decide
    · linarith

/-- A genuine uncorrected observation at most four ninths, made at
nonnegative credit c, produces a negative-credit round at offset c+1, c+4,
or c+7. The candidate list is independent of the height. -/
theorem constant_deadlines {t c : ℕ} (bank : credit t 8=c) (small : weight t*f t≤4/9) :
    credit (t+c+1) 8 = -1 ∨ credit (t+c+4) 8 = -1 ∨ credit (t+c+7) 8 = -1 := by
  let u := t+c
  obtain ⟨b0,q⟩ := initial_descent bank (by linarith)
  have q0 : f u≤4/9 := q.trans_le small
  rcases triple_or_drop b0 q0 with fail|⟨b1,r1⟩
  · exact Or.inl fail
  · have q1 : f (u+3)≤3/8 := by
      change f (u+3)=(27/8)*(f u-1/3) at r1
      linarith
    rcases triple_or_drop b1 (by linarith : f (u+3)≤4/9) with fail|⟨b2,r2⟩
    · exact Or.inr (Or.inl fail)
    · have q2 : f (u+6)≤9/64 := by
        change f (u+6)=(27/8)*(f (u+3)-1/3) at r2
        linarith
      have last : evenBit (u+6)=0 := zero_of_small (by linarith)
      apply Or.inr
      apply Or.inr
      change credit (u+6+1) 8 = -1
      rw [credit_step,last]
      change credit (u+6) 8=0 at b2
      rw [b2]
      decide

/-- At a sampled corrected crossing, an even current height implies the
machine has already reached negative credit at that very round. -/
theorem negative_at_even_crossing {t : ℕ} (phase : t%3=1)
    (hit : evenBit t=1) (small : gate t≤4/9) : credit t 8<0 := by
  by_contra! nonnegative
  have form := credit_eq_evens t
  have bank : 2≤credit t 8 := by omega
  have w : 9/4≤weight t := calc
    (9/4:ℝ) = (3/2:ℝ)^(2:ℤ) := by norm_num
    _ ≤ weight t := zpow_le_zpow_right₀ (by norm_num) bank
  have b := bit_real t
  rw [hit,Nat.cast_one] at b
  have prod := mul_le_mul_of_nonneg_right w (f_bounds t).1.le
  simp only [gate,hit,pow_one] at small
  linarith [(f_bounds (t+1)).1]

/-- The one-in-three corrected threshold at four ninths gives a bounded
decision deadline even without knowing the sign of the current credit. -/
theorem halts_by_seven {t : ℕ} (phase : t%3=1) (small : gate t≤4/9) :
    haltedBy (t+(credit t 8).toNat+7) 8 := by
  by_cases bad : credit t 8<0
  · exact ⟨t,by omega,bad⟩
  · let c := (credit t 8).toNat
    have bank : credit t 8=c := by dsimp [c]; omega
    rcases bit_cases t with z|o
    · simp only [gate,z,pow_zero,one_mul] at small
      rcases constant_deadlines bank small with h|h|h
      · exact ⟨t+c+1,by dsimp [c]; omega,by omega⟩
      · exact ⟨t+c+4,by dsimp [c]; omega,by omega⟩
      · exact ⟨t+c+7,le_rfl,by omega⟩
    · exact (bad (negative_at_even_crossing phase o small)).elim

#print axioms constant_deadlines
#print axioms negative_at_even_crossing
#print axioms halts_by_seven

end Antihydra.MahlerTernaryGate
