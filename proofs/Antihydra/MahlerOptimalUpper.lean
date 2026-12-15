import proofs.Antihydra.MahlerOptimalUpperBounds
import proofs.Antihydra.MahlerOptimalLag

namespace Antihydra.MahlerOptimalUpper

open Finset MahlerOrbit MahlerQuarter MahlerQuadratic
open private bit amplitude nextAmp data phases amplitude_bounds from proofs.Antihydra.MahlerSharp
open private bit_real from proofs.Antihydra.MahlerQuarter
open private cos_distance dist_sum switches128 from proofs.Antihydra.MahlerFourierLoss

private noncomputable def jump (n : ℕ) : ℝ := |f n-(evenBit n:ℝ)|

noncomputable def seedCorrection (N : ℕ) := correction (bit N) (amplitude N)
noncomputable def aggregateLoss (N : ℕ) : ℝ :=
  N+13*Real.pi/5*(f N-f 0)-MahlerSharp.total (13/10) N

private theorem phase_loss (n : ℕ) :
    localLoss (bit n) (nextAmp n)=1+13*Real.pi/5*(f (n+1)-f n)-MahlerSharp.harmonic (13/10) n := by
  have p := (phases n).1
  rw [p]
  unfold localLoss MahlerSharp.projected
  have h := bit_real n
  rcases bit_cases n with e|e
  · simp [e] at h
    simp [bit,nextAmp,e]
    rw [show f n = 2*f (n+1)/3 by linarith]
    ring
  · simp [e] at h
    simp [bit,nextAmp,e]
    rw [show f n=(1+2*f (n+1))/3 by linarith]
    ring

private theorem local_lower (n : ℕ) :
    (21/100)*(switchBit n:ℝ)+seedCorrection (n+1)-seedCorrection n ≤
      localLoss (bit n) (nextAmp n) := by
  obtain ⟨l,u,v,w⟩ := data n
  have h := calibrated (bit n) (bit (n+1)) l u
  rw [w,v] at h
  unfold seedCorrection
  rcases bit_cases n with e|e <;> rcases bit_cases (n+1) with d|d <;>
    simpa [bit,switchBit,e,d] using h

private theorem local_upper (n : ℕ) :
    localLoss (bit n) (nextAmp n) ≤ (23/10)*Real.pi*jump n := by
  obtain ⟨l,u,v,w⟩ := data n
  have nl : 0 ≤ nextAmp n := by split at l <;> linarith
  have nu : nextAmp n ≤ 1 := by split at u <;> linarith
  let x := 2*Real.pi/3*nextAmp n
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have x1 : x ≤ Real.pi := by
    dsimp [x]
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr nu),Real.pi_pos.le]
  have sh := Real.sin_nonneg_of_nonneg_of_le_pi x0 x1
  have sl := Real.sin_le x0
  have cl := cos_distance x x0
  have dd : jump n=amplitude n := by
    obtain ⟨ll,uu⟩ := f_bounds n
    rcases bit_cases n with e|e <;> simp [jump,bit,amplitude,e,abs_of_pos ll,
      abs_of_neg (by linarith : f n-1<0),neg_sub]
  have ax : x=Real.pi*jump n := by rw [dd,←w]; dsimp [x]; ring
  unfold localLoss
  change 1-Real.cos x+(if bit n then -(13/10) else 13/10)*(x-Real.sin x) ≤ _
  split <;> linarith only [cl,sl,sh,ax]

/-- The sharp-angle projection has a strict linear gap from its trivial slope
    exactly when the seed has a positive lower density of digit switches. -/
theorem comparison (N : ℕ) :
    21/100*(switches N:ℝ)+seedCorrection N-seedCorrection 0 ≤ aggregateLoss N ∧
    aggregateLoss N ≤ 23/5*Real.pi*(switches N+1) := by
  have iter (M : ℕ) :
      21/100*(switches M:ℝ)+seedCorrection M-seedCorrection 0 ≤ aggregateLoss M ∧
      aggregateLoss M ≤ (23/10)*Real.pi*(∑ n ∈ range M, jump n) := by
    induction M with
    | zero => simp [aggregateLoss,switches,MahlerSharp.total]
    | succ n ih =>
      have gg : MahlerSharp.total (13/10) (n+1) = MahlerSharp.total (13/10) n +
        MahlerSharp.harmonic (13/10) n := sum_range_succ _ _
      have a := local_lower n
      have b := local_upper n
      rw [phase_loss] at a b
      unfold aggregateLoss at ih ⊢
      rw [gg,sum_range_succ,show switches (n+1)=switches n+switchBit n from sum_range_succ _ _]
      push_cast
      constructor
      · linarith only [a,ih.1]
      · linarith only [b,ih.2]
  refine ⟨(iter N).1,?_⟩
  have d : jump N ≤ 1 := by
    obtain ⟨l,u⟩ := f_bounds N
    rcases bit_cases N with e|e <;> simp [jump,e,abs_of_pos l,abs_of_neg (by linarith : f N-1<0)] <;> linarith
  have z : 0 ≤ jump 0 := abs_nonneg _
  have fuel : (∑ n ∈ range N, jump n) ≤ 2*(switches N:ℝ) + 2*(jump N-jump 0) := dist_sum N
  have bound : (∑ n ∈ range N, jump n) ≤ 2*((switches N:ℝ)+1) :=
    by linarith only [fuel,d,z]
  nlinarith only [(iter N).2,mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (23/10)*Real.pi)]

private theorem terminal (N : ℕ) : -0.001 ≤ seedCorrection N := by
  obtain ⟨l,u⟩ := amplitude_bounds N
  unfold seedCorrection correction
  cases b : bit N <;> simp only [b,if_true,if_false,Bool.false_eq_true]
  · nlinarith only [sq_nonneg (amplitude N - 0.01173)]
  · have h : 0 ≤ (2/3-amplitude N)*(5.6602-1.731*(amplitude N+2/3)) :=
      mul_nonneg (sub_nonneg.mpr u) (by linarith)
    nlinarith only [h]

private theorem initial : seedCorrection 0 < 2.577 := by
  obtain ⟨fl,fu⟩ := seed_fraction_enclosure
  have b : bit 0=true := by decide +kernel
  unfold seedCorrection correction amplitude
  simp only [b,if_true]
  have lo : 0 ≤ 1-f 0 := by linarith
  have hi : 1-f 0 ≤ 0.135823 := by linarith
  have h := pow_le_pow_left₀ lo hi 2
  nlinarith only [fl,fu,h]

theorem seed_upper (N : ℕ) :
    MahlerSharp.total (13/10) N < N+3.688-0.21*(switches N:ℝ) := by
  have sf := seed_fraction_enclosure.1
  have fu := (f_bounds N).2
  have d := mul_lt_mul_of_pos_left (by linarith only [sf,fu] : f N-f 0<0.135823) Real.pi_pos
  have h := (comparison N).1
  unfold aggregateLoss at h
  linarith only [h,terminal N,initial,d,Real.pi_lt_d4]

theorem dyadic {N k : ℕ} (size : 128*2^k ≤ N) :
    MahlerSharp.total (13/10) N < N+3.688-0.21*(64+(k:ℝ)) := by
  have n := lag_count_growth (h:=1) (s:=128) (by decide) (by decide) size false
  rw [←MahlerFourierLoss.switches_as_lag,←MahlerFourierLoss.switches_as_lag,switches128] at n
  have nr : 64+(k:ℝ) ≤ (switches N:ℝ) := by exact_mod_cast n
  linarith only [seed_upper N,nr]


private theorem correction_max (n : ℕ) : seedCorrection n ≤ 3.314 := by
  obtain ⟨l,u⟩ := amplitude_bounds n
  unfold seedCorrection correction
  cases b : bit n <;> simp only [b,if_true,if_false,Bool.false_eq_true]
  · nlinarith only [pow_le_pow_left₀ l u 2,l]
  · nlinarith only [mul_nonneg l (by linarith : 0 ≤ 5.6602-1.731*amplitude n)]

/-- The upper calibration restarts at any verified observation of the harmonic. -/
theorem interval (T n : ℕ) :
    MahlerSharp.total (13/10) (T+n) - MahlerSharp.total (13/10) T ≤
      n+13*Real.pi/5*(f (T+n)-f T)-
      (21/100)*((switches (T+n):ℝ)-(switches T:ℝ))-seedCorrection (T+n)+seedCorrection T := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g : MahlerSharp.total (13/10) ((T+n)+1) = MahlerSharp.total (13/10) (T+n) +
        MahlerSharp.harmonic (13/10) (T+n) := sum_range_succ _ _
    have s : switches ((T+n)+1)=switches (T+n)+switchBit (T+n) := sum_range_succ _ _
    have h := local_lower (T+n)
    rw [phase_loss] at h
    rw [show T+(n+1)=(T+n)+1 by omega,g,s]
    push_cast
    linarith only [ih,h]

theorem after_checkpoint {T N k : ℕ} (large : 12 ≤ T) (span : T*2^k ≤ N) :
    MahlerSharp.total (13/10) N <
      MahlerSharp.total (13/10) T + ((N:ℝ)-(T:ℝ)) + 11.49 - 0.21*k := by
  have tn : T ≤ N := (Nat.le_mul_of_pos_right T (by positivity : 0<2^k)).trans span
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le tn
  have lag := lag_count_growth (h:=1) (s:=T) (by decide) large span false
  rw [←MahlerFourierLoss.switches_as_lag,←MahlerFourierLoss.switches_as_lag] at lag
  have lr : (switches T:ℝ)+(k:ℝ) ≤ (switches (T+n):ℝ) := by exact_mod_cast lag
  have f1 := (f_bounds (T+n)).2
  have f0 := (f_bounds T).1
  have delta := mul_lt_mul_of_pos_left (by linarith : f (T+n)-f T < 1) Real.pi_pos
  push_cast
  linarith only [interval T n,correction_max T,terminal (T+n),delta,Real.pi_lt_d4,lr]


private theorem switch_payment (N : ℕ) : switches N + evenBit 0 ≤ 2*evens N+evenBit N := by
  induction N with
  | zero => simp [switches,evens]
  | succ n ih =>
    rw [show switches (n+1)=switches n+switchBit n from sum_range_succ _ _,evens_step]
    rcases bit_cases n with e|e <;> rcases bit_cases (n+1) with d|d <;>
      simp [switchBit,e,d] at ih ⊢ <;> omega

/-- Even a strict saving over coefficient one forces a positive proportion
    of even seed heights if it holds uniformly in N. -/
theorem density_required (N : ℕ) (δ C : ℝ)
    (cap : MahlerSharp.total (13/10) N ≤ (1-δ)*N+C) :
    δ*N ≤ (46*Real.pi/5)*(evens N:ℝ)+36*Real.pi/5+C := by
  have init : evenBit 0=1 := by decide +kernel
  have sn : switches N ≤ 2*evens N := by
    have p := switch_payment N
    rw [init] at p
    rcases bit_cases N with h|h <;> omega
  have sr : (switches N:ℝ) ≤ 2*(evens N:ℝ) := by exact_mod_cast sn
  have sw := mul_le_mul_of_nonneg_left sr Real.pi_pos.le
  have fd : -1 ≤ f N-f 0 := by linarith only [(f_bounds N).1,(f_bounds 0).2]
  have drift := mul_le_mul_of_nonneg_left fd Real.pi_pos.le
  have h := (comparison N).2
  unfold aggregateLoss at h
  nlinarith only [cap,h,sw,drift]

#print axioms density_required

#print axioms after_checkpoint

#print axioms comparison
#print axioms seed_upper
#print axioms dyadic

end Antihydra.MahlerOptimalUpper
