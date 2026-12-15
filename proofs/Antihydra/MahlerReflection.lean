import proofs.Antihydra.MahlerQuarter

namespace Antihydra.MahlerQuarter

open Finset MahlerOrbit
open private bit_real from proofs.Antihydra.MahlerQuarter

/-- Odd polynomial used to measure reflection about the origin on the circle. -/
def response (u : ℝ) : ℝ := u*(1-u^2)*(1-3*u^2)*(1-7*u^2)
noncomputable def reflection (x : ℝ) : ℝ := response (1-2*x)

theorem reflect_neg (x : ℝ) : reflection (1-x) = -reflection x := by
  unfold reflection response
  ring

private def bracket {F : Type*} [Field F] (u v : F) : F :=
  u*(1-v^2)*(3*u^2-1)*(7*u^2-1)

private theorem upper_grid : ∀ i : Fin 144,
    bracket ((505+(i:ℚ))/648) ((504+(i:ℚ))/648) ≤ 6/5 := by decide +kernel

private theorem lower_grid : ∀ i : Fin 112,
    4/5 ≤ bracket ((504+(i:ℚ))/648) ((505+(i:ℚ))/648) := by decide +kernel

private theorem monotone_bracket {u l r : ℝ} (hl : 7/9 ≤ l) (hr : r ≤ 1)
    (hu : l ≤ u) (hv : u ≤ r) :
    bracket l r ≤ response u ∧ response u ≤ bracket r l := by
  unfold bracket
  rw [show response u = u*(1-u^2)*(3*u^2-1)*(7*u^2-1) by unfold response; ring]
  have lp : 0 ≤ l := by linarith
  have up : 0 ≤ u := by linarith
  have rp : 0 ≤ r := by linarith
  have l2 := mul_self_le_mul_self lp hu
  have r2 := mul_self_le_mul_self up hv
  have lbase := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 7/9) hl
  have rceil := mul_self_le_mul_self rp hr
  have z1 : 0 ≤ 1-r^2 := by nlinarith
  have z2 : 0 ≤ 3*l^2-1 := by nlinarith
  have z3 : 0 ≤ 7*l^2-1 := by nlinarith
  have zu1 : 0 ≤ 1-u^2 := by nlinarith
  have zu2 : 0 ≤ 3*u^2-1 := by nlinarith
  have zu3 : 0 ≤ 7*u^2-1 := by nlinarith
  have zl : 0 ≤ 1-l^2 := by nlinarith
  have zr : 0 ≤ 3*r^2-1 := by nlinarith
  have prod : 0 ≤ r*(1-l^2)*(3*r^2-1) := by positivity
  constructor <;> gcongr

private theorem wide_bounds {u : ℝ} (lo : 7/9 ≤ u) (hi : u < 1) :
    0 ≤ response u ∧ response u ≤ 6/5 ∧ (u < 77/81 → 4/5 ≤ response u) := by
  let k := ⌊648*u⌋₊
  have z : 0 ≤ 648*u := by linarith
  have kl : 504 ≤ k := Nat.le_floor (by change (504:ℝ) ≤ 648*u; linarith)
  have ku : k < 648 := (Nat.floor_lt z).mpr (by norm_num; linarith)
  have low : (k:ℝ) ≤ 648*u := Nat.floor_le z
  have high : 648*u < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have a : (k:ℝ)/648 ≤ u := by linarith
  have b : u ≤ ((k:ℝ)+1)/648 := by linarith
  have kr : (k:ℝ)+1 ≤ 648 := by exact_mod_cast ku
  have lr : (504:ℝ) ≤ k := by exact_mod_cast kl
  have H := monotone_bracket (by linarith : (7:ℝ)/9 ≤ k/648)
    (by linarith : ((k:ℝ)+1)/648 ≤ 1) a b
  let i : Fin 144 := ⟨k-504,by omega⟩
  have ie : (504:ℚ)+(i:ℚ) = k := by
    change 504+((k-504:ℕ):ℚ)=k
    rw [Nat.cast_sub kl]; norm_num
  have ie' : (505:ℚ)+(i:ℚ) = (k:ℚ)+1 := by linarith
  have U := upper_grid i
  rw [ie,ie'] at U
  have Ur : bracket (((k:ℝ)+1)/648) ((k:ℝ)/648) ≤ 6/5 := by
    unfold bracket at U ⊢
    have realU := (Rat.cast_le (K:=ℝ)).2 U
    push_cast at realU
    exact realU
  have nn : 0 ≤ response u := by
    have base := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 7/9) lo
    have cap := mul_self_le_mul_self (show 0≤u by linarith) hi.le
    have h1 : 0 ≤ 1-u^2 := by nlinarith
    have h2 : 0 ≤ 3*u^2-1 := by nlinarith
    have h3 : 0 ≤ 7*u^2-1 := by nlinarith
    rw [show response u = u*(1-u^2)*(3*u^2-1)*(7*u^2-1) by unfold response; ring]
    positivity
  refine ⟨nn,H.2.trans Ur,?_⟩
  intro us
  have kk : k < 616 := (Nat.floor_lt z).mpr (by norm_num; linarith)
  let j : Fin 112 := ⟨k-504,by omega⟩
  have je : (j:ℚ) = (i:ℚ) := rfl
  have L := lower_grid j
  rw [je,ie,ie'] at L
  apply le_trans _ H.1
  unfold bracket at L ⊢
  have realL := (Rat.cast_le (K:=ℝ)).2 L
  push_cast at realL
  exact realL

private theorem middle_bounds {u : ℝ} (lo : 1/9 ≤ u) (hi : u ≤ 1/3) :
    0 ≤ response u ∧ response u ≤ 1/5 := by
  have up : 0 ≤ u := by linarith
  have cap := mul_self_le_mul_self up hi
  have h1 : 0 ≤ 1-u^2 := by nlinarith
  have h3 : 0 ≤ 1-3*u^2 := by nlinarith
  have h7 : 0 ≤ 1-7*u^2 := by nlinarith
  have small : response u ≤ u*(1-7*u^2) := by
    unfold response
    gcongr
    calc u*(1-u^2)*(1-3*u^2) ≤ u*(1-u^2) := mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg u])
         _ ≤ u := mul_le_of_le_one_right up (by nlinarith [sq_nonneg u])
  refine ⟨by unfold response; positivity,small.trans ?_⟩
  by_cases low : u ≤ 1/5
  · exact (mul_le_of_le_one_right up (by nlinarith [sq_nonneg u])).trans low
  by_cases quarter : u ≤ 1/4
  · have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/5) (le_of_not_ge low)
    have off : 1-7*u^2 ≤ 18/25 := by nlinarith
    exact (mul_le_mul quarter off h7 (by norm_num)).trans (by norm_num)
  · have sq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) (le_of_not_ge quarter)
    have off : 1-7*u^2 ≤ 9/16 := by nlinarith
    exact (mul_le_mul hi off h7 (by norm_num)).trans (by norm_num)

/-- Times at which four consecutive heights are odd. -/
def runDigit (n : ℕ) : ℕ := if height n 8 % 16 = 1 then 1 else 0

def fourRuns (N : ℕ) : ℕ := ∑ n ∈ range N, runDigit n

noncomputable def moment (N : ℕ) : ℝ := ∑ n ∈ range N, reflection (quarter n)

private theorem two_future (n : ℕ) :
    9*f (n+2)=3*evenBit (n+2)+2*evenBit (n+3)+4*f (n+4) := by
  have a := bit_real (n+2)
  have b := bit_real (n+3)
  linarith

/-- One-sided error of the smooth reflection statistic. Only a four-odd
    run costs the extra 4/5 term. -/
theorem reflection_step (n : ℕ) :
    1-(evenBit n:ℝ)-evenBit (n+1) ≤ reflection (quarter n)+1/5+4/5*runDigit n := by
  have q := quarter_digits n
  have f2 := f_bounds (n+2)
  have f4 := f_bounds (n+4)
  have c := two_future n
  have nn : 0 ≤ (runDigit n:ℝ) := by positivity
  have neg (u : ℝ) : response (-u) = -response u := by unfold response; ring
  rcases bit_cases n with a|a <;> rcases bit_cases (n+1) with b|b <;>
    simp only [a,b,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero,zero_add] at q ⊢
  · have H := wide_bounds (by linarith [f2.2] : 7/9 ≤ 1-2*quarter n)
      (by linarith [f2.1])
    by_cases odd : height n 8 % 16=1
    · simp [runDigit,odd,reflection]
      linarith [H.1]
    · have support : 2 ≤ 3*evenBit (n+2)+2*evenBit (n+3) := by
        have no := mt (four_odd n).2 odd
        rcases bit_cases (n+2) with e|e <;> rcases bit_cases (n+3) with f|f <;> omega
      have sr : (2:ℝ) ≤ 3*evenBit (n+2)+2*evenBit (n+3) := by exact_mod_cast support
      have lb := H.2.2 (by linarith [f4.1])
      simp [runDigit,odd,reflection]
      linarith
  · have H := middle_bounds (by linarith [f2.1] : 1/9 ≤ 2*quarter n-1)
      (by linarith [f2.2])
    rw [reflection,show 1-2*quarter n= -(2*quarter n-1) by ring,neg]
    linarith [H.2]
  · have H := middle_bounds (by linarith [f2.2] : 1/9 ≤ 1-2*quarter n)
      (by linarith [f2.1])
    unfold reflection
    linarith [H.1]
  · have H := wide_bounds (by linarith [f2.1] : 7/9 ≤ 2*quarter n-1)
      (by linarith [f2.2])
    rw [reflection,show 1-2*quarter n= -(2*quarter n-1) by ring,neg]
    linarith [H.2.1]

/-- Effective linear term and two observable errors. -/
theorem reflection_bound (N : ℕ) :
    (2/5:ℝ)*N - moment N/2 - (2/5:ℝ)*fourRuns N +
      (1-(evenBit N:ℝ))/2 ≤ evens N := by
  have s : (∑ i ∈ range N, (1-(evenBit i:ℝ)-evenBit (i+1))) =
      (N:ℝ)-2*evens N+1-evenBit N := by
    induction N with
    | zero => norm_num [evens,evenBit,p,height]
    | succ N ih => rw [sum_range_succ,ih,evens_step]; push_cast; ring
  have h := sum_le_sum (fun (i : ℕ) (_ : i ∈ range N) => reflection_step i)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,s] at h
  unfold moment fourRuns
  push_cast
  linarith

theorem safe_of_reflection {N : ℕ} (hm : 30*moment N ≤ N) (hr : 8*fourRuns N ≤ N) :
    N ≤ 3*evens N := by
  have rr : (8:ℝ)*fourRuns N ≤ N := by exact_mod_cast hr
  have ce : (evenBit N:ℝ) ≤ 1 := by rcases bit_cases N with h|h <;> simp [h]
  exact_mod_cast (show (N:ℝ) ≤ 3*(evens N:ℝ) by linarith [reflection_bound N])

#print axioms reflection_bound
#print axioms safe_of_reflection

end Antihydra.MahlerQuarter
