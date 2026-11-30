import proofs.Antihydra.MahlerOrbit
import proofs.Antihydra.Subspace

namespace Antihydra.MahlerMatching

open MahlerOrbit
open private height_floor from proofs.Antihydra.Proof
open private norm_pow norm_two_two norm_nat_le from proofs.Antihydra.Subspace

/-- The two length-k rounding words agree, starting at i and j. -/
def Match (i j k : ℕ) : Prop := ∀ t < k, p (i+t) = p (j+t)

def gap (i j : ℕ) : ℕ := height j 8 - height i 8

def firstCoord (j : ℕ) : ℕ := 3^j

def secondCoord (i m : ℕ) : ℕ := 3^i*2^m

def thirdCoord (i j : ℕ) : ℕ := 2^j*gap i j

private theorem monotone_height : Monotone (fun j => height j 8) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [height]
  omega

private theorem gap_step {i j : ℕ} (hij : i ≤ j) (hp : p i = p j) :
    2 * gap (i+1) (j+1) = 3 * gap i j := by
  have a := monotone_height hij
  have b := monotone_height (Nat.succ_le_succ hij)
  change height i 8 ≤ height j 8 at a
  unfold p at hp
  change 2*(3*height j 8/2 - 3*height i 8/2) = 3*(height j 8 - height i 8)
  omega

private theorem scale {i j : ℕ} (hij : i ≤ j) (k : ℕ) (h : Match i j k) :
    2^k*gap (i+k) (j+k) = 3^k*gap i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun t ht => h t (by omega))
    have hs := gap_step (Nat.add_le_add_right hij k) (h k (by omega))
    calc _ = 2^k*(2*gap ((i+k)+1) ((j+k)+1)) := by rw [pow_succ]; ring
         _ = 3*(2^k*gap (i+k) (j+k)) := by rw [hs]; ring
         _ = _ := by rw [hk,pow_succ]; ring

theorem matching_dvd {i j k : ℕ} (hij : i ≤ j) (h : Match i j k) :
    2^(j+k) ∣ thirdCoord i j := by
  have co := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
  have d : 2^k ∣ gap i j := co.dvd_of_dvd_mul_left ⟨_,(scale hij k h).symm⟩
  rw [thirdCoord,pow_add]
  exact Nat.mul_dvd_mul_left _ d

private theorem fract_bounds (n : ℕ) : 0 < f n ∧ f n < 1 := by
  rw [fract_eq]
  obtain ⟨a,b⟩ := d_bounds n
  constructor <;> linarith

theorem matching_real {i j k : ℕ} (h : Match i j k) :
    |f j-f i| < (2/3:ℝ)^k := by
  have factor : f j-f i = (2/3:ℝ)^k*(f (j+k)-f (i+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (fun t ht => h t (by omega)),pow_succ,mul_assoc]
      congr 1
      have a := digit_fract (i+k)
      have b := digit_fract (j+k)
      rw [h k (by omega)] at a
      rw [←Nat.add_assoc j k 1,←Nat.add_assoc i k 1]
      linarith
  rw [factor,abs_mul,abs_of_pos (by positivity : 0 < (2/3:ℝ)^k)]
  exact mul_lt_of_lt_one_right (by positivity) (abs_lt.mpr
    ⟨by linarith [(fract_bounds (i+k)).2,(fract_bounds (j+k)).1],
     by linarith [(fract_bounds (i+k)).1,(fract_bounds (j+k)).2]⟩)

private theorem xt (n : ℕ) : xi*(3/2:ℝ)^n = (height n 8 : ℝ)-1+f n := by
  rw [geometric_representation,fract_eq]
  ring

theorem real_form (i m : ℕ) :
    xi*((firstCoord (i+m):ℝ)-(secondCoord i m:ℝ)) - (thirdCoord i (i+m):ℝ) =
      (2:ℝ)^(i+m)*(f (i+m)-f i) := by
  have ord := monotone_height (show i ≤ i+m by omega)
  have a : (2:ℝ)^(i+m)*(3/2:ℝ)^(i+m) = 3^(i+m) := by rw [←mul_pow]; norm_num
  have b : (2:ℝ)^(i+m)*(3/2:ℝ)^i = 3^i*2^m := by
    rw [pow_add]; calc _ = (2*(3/2:ℝ))^i*2^m := by rw [mul_pow]; ring
                        _ = _ := by norm_num
  simp only [firstCoord,secondCoord,thirdCoord,gap,Nat.cast_sub ord,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [←a,←b]
  have ra := congrArg (fun z : ℝ => (2:ℝ)^(i+m)*z) (xt (i+m))
  have rb := congrArg (fun z : ℝ => (2:ℝ)^(i+m)*z) (xt i)
  linarith only [ra,rb]

/-- The two pure coordinates have S-unit product one. The inequality bounds
    the remaining real form times the 2-adic norm of the third coordinate. -/
theorem matching_product {i m k : ℕ} (h : Match i (i+m) k) :
    |xi*((firstCoord (i+m):ℝ)-(secondCoord i m:ℝ)) - (thirdCoord i (i+m):ℝ)| *
      (padicNorm 2 (thirdCoord i (i+m)):ℝ) < (1/3:ℝ)^k := by
  obtain ⟨w,hw⟩ := matching_dvd (show i ≤ i+m by omega) h
  have normle : padicNorm 2 (thirdCoord i (i+m)) ≤ (2:ℚ)⁻¹^(i+m+k) := by
    rw [hw,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,padicNorm.mul,norm_pow,norm_two_two]
    exact mul_le_of_le_one_right (by positivity) (norm_nat_le 2 w)
  have nl : (padicNorm 2 (thirdCoord i (i+m)):ℝ) ≤ (2:ℝ)⁻¹^(i+m+k) := by
    simpa only [Rat.cast_pow,Rat.cast_inv,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 normle
  rw [real_form,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(i+m))]
  calc _ ≤ ((2:ℝ)^(i+m)*|f (i+m)-f i|)*(2:ℝ)⁻¹^(i+m+k) :=
              mul_le_mul_of_nonneg_left nl (by positivity)
       _ < ((2:ℝ)^(i+m)*(2/3:ℝ)^k)*(2:ℝ)⁻¹^(i+m+k) := by
              gcongr
              exact matching_real h
       _ = _ := by rw [pow_add (2:ℝ)⁻¹ (i+m) k,inv_pow,inv_pow,div_pow,one_div_pow]; field_simp; ring

theorem third_bounds {i m : ℕ} (hm : 0 < m) :
    firstCoord (i+m) ≤ thirdCoord i (i+m) ∧ thirdCoord i (i+m) ≤ 8*firstCoord (i+m) := by
  have hi := height_floor (i+m)
  have hs := (height_floor i).1
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have before := monotone_height (show i ≤ i+t by omega)
  change height i 8 ≤ height (i+t) 8 at before
  have end_step : height (i+(t+1)) 8 = 3*height (i+t) 8/2 := rfl
  have diff : height (i+(t+1)) 8 ≤ 4*gap i (i+(t+1)) := by
    unfold gap
    rw [end_step]
    omega
  have low := (OrbitWindow.scaled_bounds (i+(t+1))).1
  unfold OrbitWindow.scaled at low
  have cap := Nat.mul_le_mul_left (2^(i+(t+1))) diff
  have full := Nat.mul_le_mul_left (2^(i+(t+1))) (Nat.sub_le (height (i+(t+1)) 8) 1)
  have upper := Nat.mul_le_mul_left (2^(i+(t+1)))
    (Nat.sub_le (height (i+(t+1)) 8) (height i 8))
  unfold firstCoord thirdCoord
  constructor
  · change 3^(i+(t+1)) ≤ 2^(i+(t+1))*gap i (i+(t+1))
    rw [show 2^(i+(t+1))*(4*gap i (i+(t+1))) = 4*(2^(i+(t+1))*gap i (i+(t+1))) by ring] at cap
    omega
  · simpa [gap,Nat.mul_comm 8] using upper.trans hi.2

#print axioms matching_product
#print axioms third_bounds

end Antihydra.MahlerMatching
