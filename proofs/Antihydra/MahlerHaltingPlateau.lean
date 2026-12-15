import proofs.Antihydra.HaltingResidual
import proofs.Antihydra.AcceleratedTerminalPlateau

namespace Antihydra.MahlerHaltingPlateau

open MahlerOrbit MahlerQuarter HaltingResidual AcceleratedReturn AcceleratedTerminalPlateau
open private bit_real from proofs.Antihydra.MahlerQuarter
open private credit_step from proofs.Antihydra.HaltingResidual
open private shifted from proofs.Antihydra.AcceleratedOrbit

/-- Order of the genuine zero-credit plateau at an ordinary time. -/
def plateauOrder (s : ℕ) := order (height s 8-1)

private abbrev state (s : ℕ) := Z^[s] 7

private theorem state_succ (s : ℕ) : state (s+1)=Z (state s) :=
  Function.iterate_succ_apply' Z s 7

private theorem state_add (s j : ℕ) : state (s+j)=Z^[j] (state s) := by
  rw [Nat.add_comm, state, Function.iterate_add_apply]

private theorem state_eq (s : ℕ) : state s=height s 8-1 := by
  have h := shifted s
  change state s+1=height s 8 at h
  omega

private theorem bit_state (s : ℕ) : evenBit s=state s%2 := by
  have h := shifted s
  change state s+1=height s 8 at h
  unfold evenBit p
  omega

private theorem incoming_bit_zero {t : ℕ} (cp : 1≤credit t 8)
    (small : weight t*f t<1/2) : evenBit t=0 := by
  rcases bit_cases t with z|o
  · exact z
  · have bit := bit_real t
    rw [o,Nat.cast_one] at bit
    have pos := (f_bounds (t+1)).1
    have wl : (3/2:ℝ)≤weight t := by
      unfold weight
      calc (3/2:ℝ) = (3/2:ℝ)^(1:ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) cp
    have mul := mul_le_mul_of_nonneg_right wl (f_bounds t).1.le
    nlinarith

/-- A scaled residual below one half forces all incoming credit to be
    consumed by odd heights. The unscaled residual at landing is the
    original scaled one. -/
theorem initial_descent {t c : ℕ} (hc : credit t 8=c)
    (small : weight t*f t<1/2) :
    credit (t+c) 8=0 ∧ f (t+c)=weight t*f t := by
  have go (j : ℕ) (le : j≤c) :
      credit (t+j) 8=(c:ℤ)-j ∧ deficit (t+j)=deficit t := by
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      obtain ⟨atc,d⟩ := ih (by omega)
      have keep : weight (t+j)*f (t+j)<1/2 := by unfold deficit at d; linarith
      have z := incoming_bit_zero (t:=t+j) (by omega) keep
      rw [Nat.add_succ,credit_step,z,if_neg (by decide : ¬(0:ℕ)=1),odd_step _ z,d]
      push_cast
      exact ⟨by omega,rfl⟩
  obtain ⟨a,b⟩ := go c le_rfl
  have zero : credit (t+c) 8=0 := by omega
  have wt : weight (t+c)=1 := by simp [weight,zero]
  unfold deficit at b
  rw [wt,one_mul] at b
  exact ⟨zero,by linarith⟩

private theorem plateau_bits {s j : ℕ} (hj : j<plateauOrder s/3) :
    evenBit (s+3*j)=1 ∧ evenBit (s+3*j+1)=0 ∧ evenBit (s+3*j+2)=0 := by
  have o : order (state s)=plateauOrder s := by rw [state_eq]; rfl
  have e := neutral_at (u:=state s) (j:=j) (by omega)
  rw [←state_add] at e
  dsimp only [neutral] at e
  simp only [bit_state,state_succ,show s+3*j+2=s+3*j+1+1 by omega]
  exact e

private theorem three_steps {n : ℕ} (hb : evenBit n=1 ∧ evenBit (n+1)=0 ∧ evenBit (n+2)=0) :
    credit (n+3) 8=credit n 8 ∧ f n-9/19=(8/27)*(f (n+3)-9/19) := by
  have d0 := bit_real n
  have d1 := bit_real (n+1)
  have d2 := bit_real (n+2)
  rw [hb.1] at d0
  rw [hb.2.1] at d1
  rw [hb.2.2] at d2
  norm_num at d0 d1 d2
  constructor
  · simp only [show n+3=n+2+1 by omega,credit_step,hb.2.2,show n+2=n+1+1 by omega,hb.2.1,hb.1]
    norm_num
    omega
  · linarith

/-- The exact neutral-triple recurrence stops at the valuation-computed index. -/
theorem run_identity (s j : ℕ) (hj : j≤plateauOrder s/3) :
    credit (s+3*j) 8=credit s 8 ∧
    f s-9/19=(8/27:ℝ)^j*(f (s+3*j)-9/19) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨c,r⟩ := ih (by omega)
    obtain ⟨nc,nr⟩ := three_steps (plateau_bits (s:=s) (j:=j) (by omega))
    rw [show s+3*(j+1)=s+3*j+3 by omega,pow_succ]
    exact ⟨nc.trans c,by rw [r,nr]; ring⟩

private theorem exit_bits {s : ℕ} (nonzero : plateauOrder s%3≠0) :
    let n := s+3*(plateauOrder s/3)
    evenBit n=1 ∧ (evenBit (n+1)=1 ∨ evenBit (n+2)=1) := by
  have eq : order (state s)=plateauOrder s := by rw [state_eq]; rfl
  have b := exit_other (u:=state s) (by omega)
  rw [eq,←state_add] at b
  simp only [bit_state,state_succ,show ∀ n : ℕ, n+2=n+1+1 from fun _ => rfl]
  exact b

private theorem exit_floor {s : ℕ} (nonzero : plateauOrder s%3≠0) :
    (13/27:ℝ)<f (s+3*(plateauOrder s/3)) := by
  let n := s+3*(plateauOrder s/3)
  obtain ⟨a,b⟩ := exit_bits nonzero
  change evenBit n=1 at a
  change evenBit (n+1)=1 ∨ evenBit (n+2)=1 at b
  have h0 := bit_real n
  have h1 := bit_real (n+1)
  have h2 := bit_real (n+2)
  rw [a,Nat.cast_one] at h0
  have p3 := (f_bounds (n+3)).1
  have p2 := (f_bounds (n+2)).1
  change (13/27:ℝ)<f n
  rcases b with b|b
  · rw [b,Nat.cast_one] at h1
    linarith
  · have bitPos : 0≤(evenBit (n+1):ℝ) := by positivity
    rw [b,Nat.cast_one] at h2
    linarith

/-- A sub-half residual and an exit valuation divisible by three give the
    exact negative-credit round, without any all-time hypothesis. -/
theorem arithmetic_deadline {t c : ℕ} (hc : credit t 8=c) (small : weight t*f t<1/2)
    (residue : plateauOrder (t+c)%3=0) :
    credit (t+c+3*(plateauOrder (t+c)/3)+1) 8 = -1 := by
  let s := t+c
  have initial := (initial_descent hc small).1
  have run := (run_identity s (plateauOrder s/3) le_rfl).1
  have eq : order (state s)=plateauOrder s := by rw [state_eq]; rfl
  have out := (exit_even_iff (state s)).mpr (by simpa only [eq] using residue)
  rw [eq,←state_add,←bit_state] at out
  change credit (s+3*(plateauOrder s/3)+1) 8 = -1
  rw [credit_step,out,if_neg (by decide : ¬(0:ℕ)=1),run]
  change credit s 8=0 at initial
  omega

/-- Effective improvement on the constant 9/19, with a certified negative
    credit at the displayed finite deadline. -/
theorem scaled_deadline {t c : ℕ} (hc : credit t 8=c)
    (low : weight t*f t≤9/19+(4/513:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)) :
    credit (t+c+3*(plateauOrder (t+c)/3)+1) 8 = -1 := by
  let s := t+c
  let k := plateauOrder s/3
  have upper : (8/27:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  change weight t*f t≤9/19+(4/513:ℝ)*(8/27:ℝ)^k at low
  have small : weight t*f t<1/2 := by linarith
  apply arithmetic_deadline hc small
  by_contra nonzero
  have out := exit_floor (s:=s) nonzero
  have eq := (run_identity s k le_rfl).2
  have h := (initial_descent hc small).2
  change f s=weight t*f t at h
  change (13/27:ℝ)<f (s+3*k) at out
  have pos : 0<(8/27:ℝ)^k := by positivity
  have gap := mul_lt_mul_of_pos_left (show (4/513:ℝ)<f (s+3*k)-9/19 by linarith) pos
  linarith

#print axioms initial_descent
#print axioms run_identity
#print axioms arithmetic_deadline
#print axioms scaled_deadline

end Antihydra.MahlerHaltingPlateau
