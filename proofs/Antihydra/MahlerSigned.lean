import proofs.Antihydra.MahlerSignedBounds

namespace Antihydra.MahlerSigned
open Real Finset MahlerOrbit MahlerQuarter
open private bit_real from proofs.Antihydra.MahlerQuarter
open private err6 err7 from proofs.Antihydra.MahlerQuadraticBounds

noncomputable def theta (f : ℝ) := π*(f-1/2)/3
noncomputable def H (x : ℝ) := cos x+(13/10)*sin x
noncomputable def V (f : ℝ) := 2*H (2*theta f)
noncomputable def U (f : ℝ) := 2*H (2*theta f)-√3*H (3*theta f)
noncomputable def signedMoment (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (C*cos (2*π*f n)+D*sin (2*π*f n))

private theorem shifted (z : ℝ) :
    2*H (z+π/6)-√3*H z=H (z+π/2) ∧ 2*H (z-π/6)-√3*H z= -H (z+π/2) := by
  unfold H
  simp only [cos_add_pi_div_two,sin_add_pi_div_two,cos_add,sin_add,cos_sub,sin_sub,
    cos_pi_div_six,sin_pi_div_six,cos_pi_div_two,sin_pi_div_two]
  constructor <;> ring

/-- Exact removal of the current parity from the local real observable. -/
theorem transfer (n : ℕ) :
    MahlerSharp.harmonic (13/10) n = U (f n)+V (f (n+1))-V (f n) := by
  have hd := bit_real n
  have hh := half_digits n
  have ph : 2*π*half n=π*((evenBit n:ℝ)+f n) := by
    have a : 2*half n=(evenBit n:ℝ)+f n := by linarith only [hd,hh]
    linear_combination π*a
  change H (2*π*half n)=_
  rw [ph]
  unfold U V
  rcases bit_cases n with h|h
  · simp only [h,Nat.cast_zero,zero_add] at hd ⊢
    have next : 2*theta (f (n+1))=3*theta (f n)+π/6 := by
      unfold theta
      linear_combination (π/3)*hd
    rw [next,show π*f n=3*theta (f n)+π/2 by unfold theta; ring]
    linarith only [(shifted (3*theta (f n))).1]
  · simp only [h,Nat.cast_one] at hd ⊢
    have next : 2*theta (f (n+1))=3*theta (f n)-π/6 := by
      unfold theta
      linear_combination (π/3)*hd
    rw [next,show π*(1+f n)=(3*theta (f n)+π/2)+π by unfold theta; ring]
    have anti (x : ℝ) : H (x+π) = -H x := by simp [H]; ring
    rw [anti]
    linarith only [(shifted (3*theta (f n))).2]

private theorem full_major (n : ℕ) :
    U (f n)≤A+C*cos (2*π*f n)+D*sin (2*π*f n) := by
  obtain ⟨hl,hu⟩ := f_bounds n
  have lo : -(π/6)≤theta (f n) := by
    unfold theta
    nlinarith only [mul_nonneg Real.pi_pos.le hl.le]
  have hi : theta (f n)≤π/6 := by
    unfold theta
    nlinarith only [mul_le_mul_of_nonneg_left hu.le Real.pi_pos.le]
  have g := majorant lo hi
  rw [show 2*π*f n=6*theta (f n)+π by unfold theta; ring,cos_add_pi,sin_add_pi]
  unfold U H
  linarith only [g]

theorem transfer_sum (N : ℕ) :
    MahlerSharp.total (13/10) N = (∑n ∈ range N, U (f n))+V (f N)-V (f 0) := by
  induction N with
  | zero => simp [MahlerSharp.total]
  | succ n ih =>
    change (∑j ∈ range (n+1), MahlerSharp.harmonic (13/10) j)=_
    rw [sum_range_succ,sum_range_succ]
    change MahlerSharp.total (13/10) n + _ = _
    rw [ih,transfer]
    ring

private theorem v_upper (x : ℝ) : V x<3.281 := by
  let t := 2*theta x
  have h := Real.sin_sq_add_cos_sq t
  change 2*(cos t+13/10*sin t)<3.281
  have q : (2*(cos t+13/10*sin t))^2≤10.76 := by
    nlinarith only [h,sq_nonneg ((13/10)*cos t-sin t)]
  by_contra! bad
  have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.281) bad 2
  linarith only [q,z]

private theorem v_initial : 3.242<V (f 0) := by
  let x := 2*theta (f 0)
  obtain ⟨hl,hu⟩ := seed_fraction_enclosure
  have a := mul_le_mul Real.pi_gt_d6.le (show 0.364177262056≤f 0-1/2 by linarith)
    (by norm_num) Real.pi_pos.le
  have b := mul_le_mul Real.pi_lt_d6.le (show f 0-1/2≤0.364177262057 by linarith)
    (by linarith : 0≤f 0-1/2) (by norm_num)
  have l : 0.76273≤x := by dsimp [x,theta]; nlinarith only [a]
  have u : x≤0.762733 := by dsimp [x,theta]; nlinarith only [b]
  have xl (k : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.76273) l k
  have xu (k : ℕ) := pow_le_pow_left₀ (show 0≤x by linarith) u k
  have ca := err6 x (by linarith)
  have sa := err7 x (by linarith)
  change 3.242<2*(cos x+13/10*sin x)
  linarith only [ca,sa,xu 2,xu 3,xl 4,xl 5,xu 6,xu 7,l]

/-- A single signed moment of the full phase controls the target first projection
    on every genuine seed-eight prefix, with an explicit initial correction. -/
theorem signed_upper (N : ℕ) :
    MahlerSharp.total (13/10) N<A*N+signedMoment N+0.039 := by
  have s := sum_le_sum (s:=range N) (fun (i : ℕ) _ => full_major i)
  simp only [add_assoc,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at s
  rw [transfer_sum]
  unfold signedMoment
  simp only [sum_add_distrib]
  linarith only [s,v_upper (f N),v_initial]

private theorem A_lt : A<0.634 := by
  have r := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have p := Real.sqrt_nonneg (3:ℝ)
  unfold A
  nlinarith only [r,p]

theorem safe_of_signed {N : ℕ} (h : signedMoment N≤ -(0.095:ℝ)*N-2.3) :
    N≤3*evens N := by
  apply MahlerSharp.safe_of_projection
  linarith only [h,signed_upper N,mul_le_mul_of_nonneg_right A_lt.le (Nat.cast_nonneg (α:=ℝ) N)]

theorem signed_at_failure {N : ℕ} (bad : N=3*evens N+1) :
    -(0.095:ℝ)*N-1.83<signedMoment N := by
  have l := MahlerSharp.first_failure N bad
  linarith only [l,signed_upper N,mul_le_mul_of_nonneg_right A_lt.le (Nat.cast_nonneg (α:=ℝ) N)]

#print axioms safe_of_signed
#print axioms signed_at_failure
#print axioms transfer
#print axioms signed_upper
end Antihydra.MahlerSigned
