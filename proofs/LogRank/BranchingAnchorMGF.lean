import proofs.LogRank.BicliqueProbeBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Exponential moments for the binary branching recurrence and their
effect on a physical conditioning event. A reciprocal majorant gives an
explicit n-dependent estimate before the scale n t² reaches two.
The Chernoff bound uses arbitrary finite probability weights. -/

namespace LogRank.BranchingAnchorMGF

open Finset BicliqueProbeBounds
noncomputable section

def G : ℕ → ℝ → ℝ
  | 0,t => Real.cosh t
  | n+1,t => (1+(G n t)^2)/2

private theorem cosh_bound (t : ℝ) (small : |t|≤1) : Real.cosh t≤1+t^2 := by
  have sq : t^2≤1 := by nlinarith [sq_abs t,mul_self_le_mul_self (abs_nonneg t) small]
  have pos : 0<1-t^2/2 := by linarith
  calc Real.cosh t ≤ Real.exp (t^2/2) := Real.cosh_le_exp_half_sq t
       _ ≤ 1/(1-t^2/2) := Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
       _ ≤ _ := (div_le_iff₀ pos).mpr (by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr sq)])

private theorem advance {a u : ℝ} (a0 : 0≤a) (step : a<u) :
    (1+(1+2*a/u)^2)/2 ≤ 1+2*a/(u-a) := by
  have up : 0<u := a0.trans_lt step
  have vp : 0<u-a := sub_pos.mpr step
  field_simp [up,vp]
  apply (div_le_div_iff₀ (by positivity) vp).mpr
  nlinarith [pow_nonneg a0 3]

/-- Rational upper bound for the recurrence across its full stated range. -/
theorem rational_bound (n : ℕ) (t : ℝ) (small : |t|≤1) (time : (n:ℝ)*t^2<2) :
    G n t ≤ 1+2*t^2/(2-(n:ℝ)*t^2) := by
  induction n with
  | zero => simpa [G] using cosh_bound t small
  | succ n ih =>
    rw [Nat.cast_succ] at time ⊢
    have prev : (n:ℝ)*t^2<2 := by nlinarith [sq_nonneg t]
    have gn : 0≤G n t := by cases n with
      | zero => exact (Real.cosh_pos _).le
      | succ n => unfold G; positivity
    calc _ ≤ (1+(1+2*t^2/(2-(n:ℝ)*t^2))^2)/2 := by
              unfold G
              nlinarith [mul_self_le_mul_self gn (ih prev)]
         _ ≤ _ := by
              have h := advance (sq_nonneg t) (show t^2<2-(n:ℝ)*t^2 by nlinarith)
              convert h using 1
              ring

/-- On the scale (n+1)t² ≤ 1 the excess above one is at most 2/(n+2). -/
theorem small_bound (n : ℕ) (t : ℝ) (small : |t|≤1) (time : ((n:ℝ)+1)*t^2≤1) :
    G n t ≤ 1+2/((n:ℝ)+2) := by
  have prev : (n:ℝ)*t^2<2 := by nlinarith [sq_nonneg t]
  refine (rational_bound n t small prev).trans (add_le_add_left ?_ 1)
  apply (div_le_div_iff₀ (sub_pos.mpr prev) (by positivity)).mpr
  nlinarith

/-- In particular the two-sided exponential-moment bound is two. -/
theorem bound (n : ℕ) (t : ℝ) (lo : 0≤t) (hi : t≤1) (time : ((n:ℝ)+1)*t^2≤1) :
    G n t≤2 := by
  have h := small_bound n t (by rwa [abs_of_nonneg lo]) time
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  have ratio : (2:ℝ)/((n:ℝ)+2)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

variable {X : Type*} [Fintype X]

def mgf (p : Law X) (Z : X → ℝ) (t : ℝ) := p.avg (fun x ↦ Real.exp (t*Z x))

private theorem conditional_exp (p : Law X) (Z : X → ℝ) (t : ℝ) (A : Finset X)
    (hp : 0<p.prob A) :
    Real.exp (t*(p.condition A hp).avg Z) ≤ mgf p Z t/p.prob A := by
  classical
  let law := p.condition A hp
  let f (x : X) := t*Z x
  have j := convexOn_exp.map_sum_le (fun x (_ : x∈univ) ↦ law.nonneg x)
    law.total (fun x (_ : x∈univ) ↦ Set.mem_univ (f x))
  have jensen : Real.exp (law.avg f) ≤ law.avg (fun x ↦ Real.exp (f x)) := by
    simpa only [Law.avg,smul_eq_mul] using j
  calc _ = Real.exp (law.avg f) := congrArg Real.exp (law.scale t Z).symm
       _ ≤ _ := jensen
       _ ≤ _ := by
         apply (le_div_iff₀ hp).mpr
         unfold Law.avg mgf
         rw [sum_mul]
         apply sum_le_sum
         intro x _
         change ((if x∈A then p.weight x else 0)/p.prob A*Real.exp (f x))*p.prob A ≤ _
         by_cases hx:x∈A
         · simp [hx,f,mul_right_comm _ (Real.exp _),div_mul_cancel₀ _ hp.ne']
         · simp [hx,mul_nonneg (p.nonneg x) (Real.exp_pos _).le]

/-- Two-sided exponential-moment bounds control the absolute conditional
mean on every event of positive probability. -/
theorem conditional_mean (p : Law X) (Z : X → ℝ) (A : Finset X) (hp : 0<p.prob A)
    (t C : ℝ) (cp : 0<C) (upper : mgf p Z t≤C) (lower : mgf p Z (-t)≤C) :
    t*|(p.condition A hp).avg Z| ≤ Real.log (C/p.prob A) := by
  have one (s : ℝ) (hs : mgf p Z s≤C) :
      s*(p.condition A hp).avg Z≤Real.log (C/p.prob A) :=
    (Real.le_log_iff_exp_le (div_pos cp hp)).mpr ((conditional_exp p Z s A hp).trans
      (div_le_div_of_nonneg_right hs hp.le))
  rcases le_total 0 ((p.condition A hp).avg Z) with pos|neg
  · rw [abs_of_nonneg pos]; exact one t upper
  · rw [abs_of_nonpos neg]; linarith [one (-t) lower]


private def uniform [Nonempty X] : Law X where
  weight _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

private theorem uniform_avg [Nonempty X] (f : X → ℝ) :
    uniform.avg f=(∑ x,f x)/(Fintype.card X : ℝ) := by
  simp [uniform,Law.avg,←mul_sum,div_eq_inv_mul]

private theorem uniform_mass [Nonempty X] (A : Finset X) :
    uniform.prob A=(A.card:ℝ)/(Fintype.card X : ℝ) := by
  simp [uniform,Law.prob,div_eq_mul_inv]

/-- Uniform finite-average formulation, directly in terms of the size of
the physical event and sums over the full population. -/
theorem uniform_event (Z : X → ℝ) (A : Finset X) (ha : A.Nonempty) (t C : ℝ) (cp : 0<C)
    (upper : (∑ x,Real.exp (t*Z x))/(Fintype.card X : ℝ)≤C)
    (lower : (∑ x,Real.exp ((-t)*Z x))/(Fintype.card X : ℝ)≤C) :
    t*|(∑ x∈A,Z x)/(A.card:ℝ)| ≤ Real.log (C*(Fintype.card X : ℝ)/(A.card:ℝ)) := by
  classical
  letI : Nonempty X := ⟨ha.choose⟩
  let p : Law X := uniform
  have ap : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have xp : 0<(Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have pos : 0<p.prob A := (uniform_mass A).symm ▸ div_pos ap xp
  have u : mgf p Z t ≤ C := by simpa only [mgf,p,uniform_avg] using upper
  have l : mgf p Z (-t) ≤ C := by simpa only [mgf,p,uniform_avg] using lower
  have conditional : (p.condition A pos).avg Z=(∑ x∈A,Z x)/(A.card:ℝ) := by
    unfold Law.avg Law.condition
    rw [sum_div]
    conv_rhs => rw [←Finset.univ_inter A,←Finset.filter_mem_eq_inter,Finset.sum_filter]
    apply sum_congr rfl
    intro x _
    change ((if x∈A then p.weight x else 0)/p.prob A)*Z x = _
    rw [show p.prob A=(A.card:ℝ)/(Fintype.card X:ℝ) from uniform_mass A]
    by_cases hx:x∈A
    · simp [hx,p,uniform,div_eq_mul_inv,xp.ne',ap.ne',mul_comm,mul_left_comm]
    · simp [hx]
  have denom : C/p.prob A=C*(Fintype.card X:ℝ)/(A.card:ℝ) := by
    rw [show p.prob A=_ from uniform_mass A]; field_simp
  simpa only [conditional,denom] using conditional_mean p Z A pos t C cp u l

end
end LogRank.BranchingAnchorMGF
