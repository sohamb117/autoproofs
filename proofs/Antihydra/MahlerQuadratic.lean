import proofs.Antihydra.MahlerQuadraticBounds
import proofs.Antihydra.MahlerQuarter

namespace Antihydra.MahlerQuadratic

open Finset MahlerOrbit MahlerQuarter
open private bit_real from proofs.Antihydra.MahlerQuarter

noncomputable def potential (x : ℝ) : ℝ := 9*x*(1-x)/2
noncomputable def harmonic (n : ℕ) : ℝ :=
  Real.cos (2*Real.pi*half n) + 3/4*Real.sin (2*Real.pi*half n)

noncomputable def projection (N : ℕ) : ℝ := ∑ n ∈ range N, harmonic n

def switchBit (n : ℕ) : ℕ := if evenBit n = evenBit (n+1) then 0 else 1
def switches (N : ℕ) : ℕ := ∑ n ∈ range N, switchBit n

private theorem local_lower (n : ℕ) :
    1 - 37/25*(evenBit n : ℝ) + potential (f (n+1)) - potential (f n) ≤ harmonic n := by
  have d := bit_real n
  have h := half_digits n
  obtain ⟨lo,hi⟩ := f_bounds (n+1)
  unfold potential harmonic
  rcases bit_cases n with e|e
  · simp [e] at h d ⊢
    rw [show half n = f (n+1)/3 by linarith,show f n = 2*f (n+1)/3 by linarith,
      show 2*Real.pi*(f (n+1)/3) = 2*Real.pi/3*f (n+1) by ring]
    linarith only [(lower_branches lo.le hi.le).1]
  · simp [e] at h d ⊢
    rw [show half n = (2+f (n+1))/3 by linarith,show f n = (1+2*f (n+1))/3 by linarith,
      show 2*Real.pi*((2+f (n+1))/3) = 2*Real.pi - 2*Real.pi/3*(1-f (n+1)) by ring,
      Real.cos_two_pi_sub,Real.sin_two_pi_sub]
    linarith only [(lower_branches (by linarith : 0 ≤ 1-f (n+1)) (by linarith)).2]

private theorem local_upper (n : ℕ) :
    harmonic n ≤ 1 + (3*Real.pi/2)*(f (n+1)-f n) - (switchBit n : ℝ)/40 := by
  have d := bit_real n
  have d' := bit_real (n+1)
  have h := half_digits n
  obtain ⟨fl,fu⟩ := f_bounds (n+1)
  obtain ⟨f2l,f2u⟩ := f_bounds ((n+1)+1)
  have pp := Real.pi_pos
  unfold harmonic
  rcases bit_cases n with e|e
  · simp [e] at h d
    let x := 2*Real.pi/3*f (n+1)
    have x0 : 0 ≤ x := by dsimp [x]; positivity
    have x1 : x ≤ 2*Real.pi/3 := by dsimp [x]; nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr fu.le)]
    have phase : 2*Real.pi*half n = x := by dsimp [x]; rw [show half n = f (n+1)/3 by linarith]; ring
    have drift : (3*Real.pi/2)*(f (n+1)-f n) = 3/4*x := by
      rw [show f n = 2*f (n+1)/3 by linarith]; dsimp [x]; ring
    rw [phase,drift]
    have au := (upper_branches x0 x1).1
    rcases bit_cases (n+1) with ee|ee
    · simp [switchBit,e,ee]
      linarith only [au,loss_nonneg x]
    · simp [ee] at d'
      have far : Real.pi/6 ≤ x := by
        dsimp [x]
        nlinarith only [mul_nonneg pp.le (by linarith : 0 ≤ f (n+1)-1/3),pp.le]
      simp [switchBit,e,ee]
      linarith only [au,switch_loss far x1]
  · simp [e] at h d
    let x := 2*Real.pi/3*(1-f (n+1))
    have hf : 0 ≤ 1-f (n+1) := sub_nonneg.mpr fu.le
    have x0 : 0 ≤ x := by dsimp [x]; positivity
    have x1 : x ≤ 2*Real.pi/3 := by dsimp [x]; nlinarith only [mul_nonneg pp.le fl.le]
    have phase : 2*Real.pi*half n = 2*Real.pi-x := by
      dsimp [x]; rw [show half n = (2+f (n+1))/3 by linarith]; ring
    have drift : (3*Real.pi/2)*(f (n+1)-f n) = -(3/4*x) := by
      rw [show f n = (1+2*f (n+1))/3 by linarith]; dsimp [x]; ring
    rw [phase,Real.cos_two_pi_sub,Real.sin_two_pi_sub,drift]
    have au := (upper_branches x0 x1).2
    rcases bit_cases (n+1) with ee|ee
    · simp [ee] at d'
      have far : Real.pi/6 ≤ x := by
        dsimp [x]
        nlinarith only [mul_nonneg pp.le (by linarith : 0 ≤ 2/3-f (n+1)),pp.le]
      simp [switchBit,e,ee]
      linarith only [au,switch_loss far x1]
    · simp [switchBit,e,ee]
      linarith only [au,loss_nonneg x]

/-- Both projected harmonic estimates for the actual seed-eight orbit. -/
theorem two_sided (N : ℕ) :
    (N : ℝ) - 37/25*(evens N : ℝ) + potential (f N)-potential (f 0) ≤ projection N ∧
    projection N ≤ N + (3*Real.pi/2)*(f N-f 0) - (switches N : ℝ)/40 := by
  induction N with
  | zero => simp [evens,projection,switches]
  | succ n ih =>
    have g : projection (n+1) = projection n + harmonic n := sum_range_succ _ _
    have s : switches (n+1) = switches n + switchBit n := sum_range_succ _ _
    rw [g,s,evens_step]
    push_cast
    constructor
    · linarith only [ih.1,local_lower n]
    · linarith only [ih.2,local_upper n]

theorem seed_upper (N : ℕ) :
    projection N < N + 641/1000 - (switches N : ℝ)/40 := by
  have uf := (f_bounds N).2
  have sf := seed_fraction_enclosure.1
  have d : f N-f 0 < 0.13583 := by linarith only [uf,sf]
  have dm := mul_lt_mul_of_pos_left d Real.pi_pos
  have p := Real.pi_lt_d4
  linarith only [(two_sided N).2,dm,p]

private theorem initial_potential : potential (f 0) < 529/1000 := by
  obtain ⟨l,u⟩ := seed_fraction_enclosure
  have h := (f_bounds 0).1
  unfold potential
  nlinarith only [l,u,sq_nonneg (f 0-0.86417)]

theorem sufficient (N : ℕ) (h : projection N ≤ 38/75*N-529/1000) : N ≤ 3*evens N := by
  have p : 0 ≤ potential (f N) := by
    unfold potential
    obtain ⟨l,u⟩ := f_bounds N
    have hf : 0 ≤ 1-f N := sub_nonneg.mpr u.le
    positivity
  have : (N : ℝ) ≤ 3*(evens N : ℝ) := by
    linarith only [h,(two_sided N).1, initial_potential,p]
  exact_mod_cast this

theorem first_bad_obstruction (N : ℕ) (bad : N = 3*evens N+1) :
    38/75*N-36/1000 < projection N := by
  have p : 0 ≤ potential (f N) := by
    unfold potential
    obtain ⟨l,u⟩ := f_bounds N
    have hf : 0 ≤ 1-f N := sub_nonneg.mpr u.le
    positivity
  have rb : (N : ℝ) = 3*(evens N : ℝ)+1 := by exact_mod_cast bad
  linarith only [rb,p,initial_potential,(two_sided N).1]

#print axioms two_sided
#print axioms sufficient
#print axioms first_bad_obstruction

end Antihydra.MahlerQuadratic
