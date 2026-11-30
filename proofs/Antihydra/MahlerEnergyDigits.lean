import proofs.Antihydra.MahlerEnergy

namespace Antihydra.MahlerOrbit

open Finset

/-- A centered parity digit, +1 at an even height and -1 at an odd one. -/
def signDigit (n : ℕ) : ℤ := 1 - 2*(p n:ℤ)

/-- Integer numerator of the length-L convolution of the centered parity digits. -/
def numerator : ℕ → ℕ → ℤ
  | 0, _ => 0
  | L+1, n => 3^L*signDigit n + 2*numerator L (n+1)

noncomputable def approxSign (L n : ℕ) : ℝ := (numerator L n:ℝ)/3^L

private theorem abs_signDigit (n : ℕ) : |(signDigit n:ℝ)| = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (height n 8) with h | h <;> norm_num [signDigit,p,h]

private theorem approx_step (L n : ℕ) :
    approxSign (L+1) n = ((signDigit n:ℝ) + 2*approxSign L (n+1))/3 := by
  simp [approxSign,numerator,pow_succ]
  field_simp
  ring

theorem approx_bounded (L n : ℕ) : |approxSign L n| ≤ 1 := by
  induction L generalizing n with
  | zero => simp [approxSign,numerator]
  | succ L ih =>
    rw [approx_step,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    have h := abs_add_le (signDigit n:ℝ) (2*approxSign L (n+1))
    rw [abs_signDigit,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith [ih (n+1)]

/-- The truncation error is a single future fractional part, with known scale. -/
theorem approx_error (L n : ℕ) :
    2*f n - 1 - approxSign L n = (2/3:ℝ)^L * (2*f (n+L)-1) := by
  induction L generalizing n with
  | zero => simp [approxSign,numerator]
  | succ L ih =>
    rw [approx_step,pow_succ,show n+(L+1)=n+1+L by omega]
    have hd : (signDigit n:ℝ) = 1 - 2*(p n:ℝ) := by simp [signDigit]
    rw [hd]
    have h := ih (n+1)
    linarith [digit_fract n,congrArg (fun x : ℝ => (2/3)*x) h]

private theorem frac_sign_bounded (n : ℕ) : |2*f n-1| ≤ 1 := by
  rw [fract_eq,abs_le]
  have := d_bounds n
  constructor <;> linarith [this.1,this.2]

noncomputable def approxPair (L h n : ℕ) : ℝ :=
  (approxSign L n + approxSign L (n+h))/2

private theorem abs_pair (n h : ℕ) : |pair h n| ≤ 1 := by
  unfold pair
  rw [fract_eq,fract_eq,abs_le]
  have := d_bounds n
  have hj := d_bounds (n+h)
  constructor <;> linarith [this.1,this.2,hj.1,hj.2]

private theorem abs_approx_pair (L h n : ℕ) : |approxPair L h n| ≤ 1 := by
  rw [approxPair,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  linarith [abs_add_le (approxSign L n) (approxSign L (n+h)),
    approx_bounded L n,approx_bounded L (n+h)]

theorem approx_pair_error (L h n : ℕ) :
    |pair h n-approxPair L h n| ≤ (2/3:ℝ)^L := by
  have hu (i : ℕ) : |2*f i-1-approxSign L i| ≤ (2/3:ℝ)^L := by
    rw [approx_error,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2/3:ℝ)^L)]
    exact mul_le_of_le_one_right (by positivity) (frac_sign_bounded _)
  rw [show pair h n-approxPair L h n =
    ((2*f n-1-approxSign L n)+(2*f (n+h)-1-approxSign L (n+h)))/2 by
      unfold pair approxPair; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  linarith [abs_add_le (2*f n-1-approxSign L n) (2*f (n+h)-1-approxSign L (n+h)),
    hu n,hu (n+h)]

/-- Unnormalized integer statistic of the length-(L+h) parity words. -/
def digitEnergy (N h L : ℕ) : ℤ := ∑ n ∈ range N, (numerator L n + numerator L (n+h))^2

theorem pair_energy_upper (N h L : ℕ) :
    pairEnergy N h ≤ (digitEnergy N h L:ℝ)/(4*3^(2*L)) + N*(2*(2/3:ℝ)^L) := by
  have hs (n : ℕ) :
      (pair h n)^2 ≤ ((numerator L n + numerator L (n+h):ℤ):ℝ)^2/(4*3^(2*L)) +
      2*(2/3:ℝ)^L := by
    have hd := approx_pair_error L h n
    have ha : |pair h n+approxPair L h n| ≤ 2 := by
      linarith [abs_add_le (pair h n) (approxPair L h n),abs_pair n h,abs_approx_pair L h n]
    have hm := mul_le_mul hd ha (abs_nonneg _) (by positivity : 0 ≤ (2/3:ℝ)^L)
    rw [←abs_mul,show (pair h n-approxPair L h n)*(pair h n+approxPair L h n)
      = (pair h n)^2-(approxPair L h n)^2 by ring,abs_le] at hm
    have he : (approxPair L h n)^2 =
        ((numerator L n + numerator L (n+h):ℤ):ℝ)^2/(4*3^(2*L)) := by
      rw [show (2*L) = L+L by omega,pow_add]
      unfold approxPair approxSign
      push_cast
      field_simp
      ring_nf
      simp
    linarith [hm.2]
  have H := sum_le_sum fun (n : ℕ) (_ : n ∈ range N) => hs n
  simpa [pairEnergy,digitEnergy,sum_add_distrib,div_eq_mul_inv,←sum_mul,nsmul_eq_mul] using H

/-- A uniform bound on one explicit integer statistic of thirty consecutive
    digits would settle every outstanding seed-8 prefix. -/
theorem safe_of_word_energy
    (estimate : ∀ N : ℕ, 1571160 < N →
       5000 * digitEnergy N 6 24 ≤ 549 * 4 * 3^48 * (N:ℤ)) :
    ∀ N, ¬haltedBy N 8 := by
  apply safe_of_tail_energy
  intro N hN
  have he : (5000:ℝ)*(digitEnergy N 6 24:ℝ) ≤ 549*4*3^48*(N:ℝ) := by
    exact_mod_cast estimate N hN
  have b := pair_energy_upper N 6 24
  norm_num at b he
  linarith

#print axioms safe_of_word_energy

end Antihydra.MahlerOrbit
