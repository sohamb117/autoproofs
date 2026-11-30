import proofs.Antihydra.MahlerHaltingPlateau

namespace Antihydra.MahlerHaltingPremium

open MahlerOrbit MahlerQuarter HaltingResidual MahlerHaltingPlateau
open AcceleratedTerminalPlateau
open private credit_step from proofs.Antihydra.HaltingResidual
open private state state_add state_eq bit_state exit_bits from proofs.Antihydra.MahlerHaltingPlateau

/-- Under sustained solvency, an even hit at positive credit costs a strict
    one-sixth residual premium above the neutral fixed point. -/
theorem positive_hit (safe : ∀ n, ¬haltedBy n 8) {n : ℕ}
    (pos : 1≤credit n 8) (hit : evenBit n=1) :
    9/19+1/6<weight n*f n := by
  have next : 9/19<weight (n+1)*f (n+1) := by
    by_contra! low
    obtain ⟨j,hj⟩ := halts_of_le low
    exact safe j hj
  have w : (3/2:ℝ)≤weight n := by
    unfold weight
    calc (3/2:ℝ) = (3/2:ℝ)^(1:ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) pos
  have h := even_step n hit
  unfold deficit at h
  linarith

private theorem descend (safe : ∀ n, ¬haltedBy n 8) {t c : ℕ} (hc : credit t 8=c)
    (low : weight t*f t≤9/19+1/6) :
    credit (t+c) 8=0 ∧ f (t+c)=weight t*f t := by
  have go (j : ℕ) (le : j≤c) :
      credit (t+j) 8=(c:ℤ)-j ∧ deficit (t+j)=deficit t := by
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      obtain ⟨atc,d⟩ := ih (by omega)
      have z : evenBit (t+j)=0 := by
        rcases bit_cases (t+j) with z|o
        · exact z
        · have h := positive_hit safe (n:=t+j) (by omega) o
          unfold deficit at d
          linarith
      rw [Nat.add_succ,credit_step,z,if_neg (by decide : ¬(0:ℕ)=1),odd_step _ z,d]
      push_cast
      exact ⟨by omega,rfl⟩
  obtain ⟨a,b⟩ := go c le_rfl
  have zero : credit (t+c) 8=0 := by omega
  have wt : weight (t+c)=1 := by simp [weight,zero]
  unfold deficit at b
  rw [wt,one_mul] at b
  exact ⟨zero,by linarith⟩

private theorem exit_premium (safe : ∀ n, ¬haltedBy n 8) {s : ℕ}
    (zero : credit s 8=0) : 9/19+4/81<f (s+3*(plateauOrder s/3)) := by
  let n := s+3*(plateauOrder s/3)
  have c0 : credit n 8=0 := ((run_identity s _ le_rfl).1).trans zero
  have nonzero : plateauOrder s%3≠0 := by
    intro r
    have eq : order (state s)=plateauOrder s := by rw [state_eq]; rfl
    have out := (exit_even_iff (state s)).mpr (by simpa only [eq] using r)
    rw [eq,←state_add,←bit_state] at out
    change evenBit n=0 at out
    have neg : credit (n+1) 8<0 := by rw [credit_step,out,c0]; decide
    exact safe (n+1) ⟨n+1,le_rfl,neg⟩
  obtain ⟨first,second⟩ := exit_bits nonzero
  change evenBit n=1 at first
  change evenBit (n+1)=1 ∨ evenBit (n+2)=1 at second
  have c1 : credit (n+1) 8=2 := by rw [credit_step,if_pos first,c0]; decide
  have next : 9/19+1/6<weight (n+1)*f (n+1) := by
    rcases bit_cases (n+1) with z|o
    · have two : evenBit (n+2)=1 := by omega
      have c2 : credit (n+2) 8=1 := by
        rw [show n+2=n+1+1 by omega,credit_step,z,c1]; decide
      have h := positive_hit safe (n:=n+2) c2.ge two
      have eq := odd_step (n+1) z
      unfold deficit at eq
      linarith
    · exact positive_hit safe (by omega) o
  have eq := even_step n first
  have w0 : weight n=1 := by simp [weight,c0]
  unfold deficit at eq
  rw [w0] at eq
  change 9/19+4/81<f n
  linarith

/-- Crossing the amplified threshold implies finite halting. The residue
    controls the length of the neutral plateau at the zero-credit landing. -/
theorem amplified_trigger {t c : ℕ} (hc : credit t 8=c)
    (low : weight t*f t≤9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)) :
    ∃ n, haltedBy n 8 := by
  by_contra contrary
  have safe : ∀ n, ¬haltedBy n 8 := not_exists.mp contrary
  let s := t+c
  let k := plateauOrder s/3
  have up : (8/27:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  change weight t*f t≤9/19+(4/81:ℝ)*(8/27:ℝ)^k at low
  obtain ⟨zero,land⟩ := descend safe hc (by linarith)
  change f s=weight t*f t at land
  have premium := exit_premium (s:=s) safe zero
  change 9/19+4/81<f (s+3*k) at premium
  have eq := (run_identity s k le_rfl).2
  have pos : 0<(8/27:ℝ)^k := by positivity
  have scaled := mul_lt_mul_of_pos_left (show (4/81:ℝ)<f (s+3*k)-9/19 by linarith) pos
  linarith

#print axioms positive_hit
#print axioms amplified_trigger

end Antihydra.MahlerHaltingPremium
