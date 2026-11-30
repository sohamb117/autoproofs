import proofs.Antihydra.QuantitativeWindows
import proofs.Antihydra.Subspace

namespace Antihydra.QuantitativeArithmetic
open OrbitWindow QuantitativeWindows Finset

open private product_estimate wt_unit enumerate_sum enumerated spots norm_pow norm_two_three
  norm_three_two norm_two_two norm_three_three from proofs.Antihydra.Subspace

/-- Even offsets in the arithmetic window [n,2n). -/
def offsets (n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => Antihydra.height (n+i) 8 % 2 = 0)

def firstCoordinate (n : ℕ) : ℕ := 3^n * scaled n

/-- The absolute time at position i in the ordered list of even times. -/
def time (n : ℕ) (i : Fin (offsets n).card) : ℕ :=
  n + ((offsets n).orderIsoOfFin rfl i).val

theorem time_mem (n : ℕ) (i : Fin (offsets n).card) :
    n ≤ time n i ∧ time n i < 2*n := by
  have h := ((offsets n).orderIsoOfFin rfl i).property
  have lt := mem_range.mp (mem_filter.mp h).1
  unfold time
  omega

theorem time_increasing (n : ℕ) : StrictMono (time n) := by
  intro i j hij
  have h := ((offsets n).orderIsoOfFin rfl).strictMono hij
  exact Nat.add_lt_add_left h n

/-- Coordinates of the unscaled integer vector X from the window. -/
def coordinate (n : ℕ) : Fin ((offsets n).card+1) → ℕ :=
  Fin.cases (firstCoordinate n) (fun i => weight n (time n i))

theorem sum_coordinates (n : ℕ) :
    ∑ i, coordinate n i = scaled (2*n) := by
  have he := enumerate_sum (n:=n) (k:=(offsets n).card) (show (spots n).card=(offsets n).card by rfl)
  have h : (∑ i : Fin (offsets n).card, weight n (time n i)) = weightSum n n := by
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [enumerated, dif_pos (show (spots n).card=(offsets n).card by rfl)]
    rfl
  rw [Fin.sum_univ_succ]
  change firstCoordinate n + (∑ i, weight n (time n i)) = _
  rw [h,show 2*n=n+n by omega,scaled_window]
  rfl

theorem weight_unit (n t : ℕ) :
    (weight n t:ℚ)*padicNorm 2 (weight n t)*padicNorm 3 (weight n t) = 1 :=
  wt_unit n t

theorem first_pos (n : ℕ) : 0 < firstCoordinate n :=
  lt_of_lt_of_le (by positivity) (window_first_coordinate n).1

theorem coordinate_pos (n : ℕ) (i : Fin ((offsets n).card+1)) : 0 < coordinate n i := by
  refine Fin.cases (first_pos n) (fun j => ?_) i
  change 0 < 2^_ * 3^_
  positivity

/-- The first coordinate realizes the archimedean maximum. -/
theorem coordinate_le_first (n : ℕ) (i : Fin ((offsets n).card+1)) :
    coordinate n i ≤ firstCoordinate n := by
  refine Fin.cases le_rfl (fun j => ?_) i
  have tm := time_mem n j
  have up := weight_upper tm.1 tm.2
  have p : 2^n ≤ 3^n := Nat.pow_le_pow_left (by decide) n
  have eq : (9:ℕ)^n = 3^n*3^n := by rw [←mul_pow]; norm_num
  have b := (window_first_coordinate n).1
  rw [eq] at b
  change weight n (time n j) ≤ _
  exact up.trans ((Nat.mul_le_mul_right (3^n) p).trans (by unfold firstCoordinate; omega))

/-- Local maximum norm with respect to the input coordinates, before changing forms. -/
def localMax (p n : ℕ) : ℚ :=
  univ.sup' univ_nonempty (fun i => padicNorm p (coordinate n i))

theorem le_localMax (p n : ℕ) (i : Fin ((offsets n).card+1)) :
    padicNorm p (coordinate n i) ≤ localMax p n :=
  le_sup' (fun j => padicNorm p (coordinate n j)) (mem_univ i)

theorem localMax_pos (p n : ℕ) [Fact p.Prime] : 0 < localMax p n := by
  let i : Fin ((offsets n).card+1) := 0
  have ne : (coordinate n i:ℚ) ≠ 0 := by exact_mod_cast (coordinate_pos n i).ne'
  exact lt_of_lt_of_le (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero ne).symm)
    (le_localMax p n i)

theorem localMax_le_one (p n : ℕ) [Fact p.Prime] : localMax p n ≤ 1 := by
  apply Finset.sup'_le
  intro i _
  exact_mod_cast (padicNorm.of_int (p:=p) (coordinate n i:ℤ))

/-- Product of the three local maximum norms. For a nonempty list of even times,
    the vector contains a 2,3-unit and the other local maximum norms are one. -/
def height (n : ℕ) : ℚ := firstCoordinate n * localMax 2 n * localMax 3 n

theorem height_pos (n : ℕ) : 0 < height n :=
  mul_pos (mul_pos (by exact_mod_cast first_pos n) (localMax_pos _ _)) (localMax_pos _ _)

theorem height_le (n : ℕ) : height n ≤ (firstCoordinate n:ℚ) := by
  calc
    height n ≤ (firstCoordinate n:ℚ)*1*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (localMax_le_one 2 n) (Nat.cast_nonneg _))
        (localMax_le_one 3 n) (localMax_pos 3 n).le (by positivity)
    _ = _ := by ring

theorem height_lower (n : ℕ) (i : Fin (offsets n).card) :
    21*((3:ℚ)/2)^n ≤ height n := by
  let w := weight n (time n i)
  have hw : (0:ℚ)<w := by exact_mod_cast coordinate_pos n i.succ
  have h2 : padicNorm 2 w ≤ localMax 2 n := le_localMax 2 n i.succ
  have h3 : padicNorm 3 w ≤ localMax 3 n := le_localMax 3 n i.succ
  have hprod := mul_le_mul h2 h3 (padicNorm.nonneg _) (localMax_pos 2 n).le
  have u : (w:ℚ)*padicNorm 2 w*padicNorm 3 w=1 := weight_unit _ _
  have ratio : 21*(3:ℚ)^(time n i)*w ≤ firstCoordinate n * (2:ℚ)^(time n i) := by
    exact_mod_cast (first_weight_ratio (time_mem n i).2).1
  have hr : 21*((3:ℚ)/2)^(time n i) ≤ (firstCoordinate n:ℚ)/w := by
    rw [div_pow,le_div_iff₀ hw,mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [ratio]
  calc
    21*((3:ℚ)/2)^n ≤ 21*((3:ℚ)/2)^(time n i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (time_mem n i).1) (by norm_num)
    _ ≤ (firstCoordinate n:ℚ)/w := hr
    _ = (firstCoordinate n:ℚ)*(padicNorm 2 w*padicNorm 3 w) := by
      apply (div_eq_iff hw.ne').2
      calc _ = (firstCoordinate n:ℚ)*1 := by ring
           _ = _ := by rw [←u]; ring
    _ ≤ height n := by
      unfold height
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)

theorem pure_two (n t : ℕ) :
    padicNorm 2 (weight n t) = ((2:ℚ)⁻¹)^t := by
  unfold weight
  push_cast
  simp only [padicNorm.mul,norm_pow,norm_two_two,norm_two_three,one_pow,mul_one]

theorem pure_three (n t : ℕ) :
    padicNorm 3 (weight n t) = ((3:ℚ)⁻¹)^(2*n-1-t) := by
  unfold weight
  push_cast
  simp only [padicNorm.mul,norm_pow,norm_three_three,norm_three_two,one_pow,one_mul]

/-- The exact sixteenth-power slack needed before division by projective height. -/
theorem window_slack {n : ℕ} (hn : 64 ≤ n) :
    (8*((3:ℚ)/4)^n)^16*(8*9^n) ≤ 1 := by
  have small : (9*((3:ℚ)/4)^16)^n ≤ (9*((3:ℚ)/4)^16)^64 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  calc _ = 8^17*(9*((3:ℚ)/4)^16)^n := by
          rw [mul_pow,mul_pow,←pow_mul, Nat.mul_comm n 16,pow_mul]
          ring
       _ ≤ 8^17*(9*((3:ℚ)/4)^16)^64 := mul_le_mul_of_nonneg_left small (by positivity)
       _ ≤ _ := by norm_num

/-- The first place-2 form is the sum; all its remaining forms are coordinates. -/
def formTwo (n : ℕ) : Fin ((offsets n).card+1) → ℚ :=
  Fin.cases (padicNorm 2 (∑ i, coordinate n i : ℕ))
    (fun i => padicNorm 2 (coordinate n i.succ))

def product (n : ℕ) : ℚ :=
  ∏ i, ((coordinate n i:ℚ) * formTwo n i * padicNorm 3 (coordinate n i))

theorem product_bound (n : ℕ) : product n ≤ 8*((3:ℚ)/4)^n := by
  unfold product
  rw [Fin.prod_univ_succ]
  have hu : (∏ i : Fin (offsets n).card, ((coordinate n i.succ:ℚ)*formTwo n i.succ*
      padicNorm 3 (coordinate n i.succ))) = 1 :=
    Finset.prod_eq_one (fun i _ => weight_unit n (time n i))
  rw [hu,mul_one]
  change (firstCoordinate n:ℚ) * padicNorm 2 (∑ i,coordinate n i : ℕ) *
    padicNorm 3 (firstCoordinate n) ≤ _
  rw [sum_coordinates,mul_right_comm]
  exact product_estimate n

/-- The three normalized absolute values, with place indices infinity, two, three. -/
def ratio (n : ℕ) (v : Fin 3) (i : Fin ((offsets n).card+1)) : ℚ :=
  ![(coordinate n i:ℚ)/firstCoordinate n, formTwo n i/localMax 2 n,
    padicNorm 3 (coordinate n i)/localMax 3 n] v

/-- These three factors at every coordinate are exactly the normalized absolute
    values entering Evertse--Ferretti's individual inequalities. -/
def normalizedProduct (n : ℕ) : ℚ :=
  ∏ i, ((coordinate n i:ℚ)/(firstCoordinate n) * (formTwo n i / localMax 2 n) *
    (padicNorm 3 (coordinate n i)/localMax 3 n))

theorem normalized_product_eq (n : ℕ) :
    normalizedProduct n = product n / (height n)^((offsets n).card+1) := by
  unfold normalizedProduct product height
  simp only [div_mul_div_comm,Finset.prod_div_distrib, Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

/-- Product form of the normalized exponent deficit, written without real powers:
    the exponent sum is at most -d-1/16 for d = (offsets n).card + 1. -/
theorem normalized_product_saving {n : ℕ} (hn : 64 ≤ n) :
    (normalizedProduct n)^16 * (height n)^(16*((offsets n).card+1)+1) ≤ 1 := by
  have hpos := height_pos n
  have pnon : 0 ≤ product n := by
    unfold product
    apply Finset.prod_nonneg
    intro i _
    have t : 0 ≤ formTwo n i :=
      Fin.cases (padicNorm.nonneg _) (fun _ => padicNorm.nonneg _) i
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) t) (padicNorm.nonneg _)
  have hc : height n ≤ 8*9^n := (height_le n).trans
    (by exact_mod_cast (window_first_coordinate n).2.1)
  calc _ = (product n)^16 * height n := by
          rw [normalized_product_eq, div_pow, ←pow_mul,pow_succ, Nat.mul_comm 16]
          field_simp
          ring
       _ ≤ (8*((3:ℚ)/4)^n)^16*(8*9^n) :=
         mul_le_mul (pow_le_pow_left₀ pnon (product_bound n) 16) hc hpos.le (by positivity)
       _ ≤ 1 := window_slack hn


theorem localMax_other_prime (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (i : Fin (offsets n).card) : localMax p n = 1 := by
  have h2 : padicNorm p (2:ℚ) = 1 := padicNorm.padicNorm_of_prime_of_ne hp2
  have h3 : padicNorm p (3:ℚ) = 1 := padicNorm.padicNorm_of_prime_of_ne hp3
  have h := le_localMax p n i.succ
  change padicNorm p (weight n (time n i)) ≤ _ at h
  unfold weight at h
  push_cast at h
  exact le_antisymm (localMax_le_one p n)
    (by simpa only [padicNorm.mul, norm_pow, h2, h3, one_pow, mul_one] using h)

private theorem norm_sum_le {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (C : ℚ) (hC : 0 ≤ C) (h : ∀ i ∈ s, padicNorm p (f i) ≤ C) :
    padicNorm p (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact padicNorm.nonarchimedean.trans (max_le (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj))))

private theorem formTwo_le (n : ℕ) (i : Fin ((offsets n).card+1)) :
    formTwo n i ≤ localMax 2 n := by
  refine Fin.cases ?_ (fun j => le_localMax 2 n j.succ) i
  change padicNorm 2 (∑ j, coordinate n j : ℕ) ≤ _
  rw [Nat.cast_sum]
  exact norm_sum_le _ _ _ _ (localMax_pos _ _).le (fun j _ => le_localMax _ _ j)

theorem ratio_le_one (n : ℕ) (v : Fin 3) (i : Fin ((offsets n).card+1)) :
    ratio n v i ≤ 1 := by
  fin_cases v
  · exact (div_le_one (by exact_mod_cast first_pos n)).2 (by exact_mod_cast coordinate_le_first n i)
  · exact (div_le_one (localMax_pos _ _)).2 (formTwo_le n i)
  · exact (div_le_one (localMax_pos _ _)).2 (le_localMax _ _ i)

private theorem inv_le_norm {p a : ℕ} [Fact p.Prime] (ha : 0 < a) :
    (a:ℚ)⁻¹ ≤ padicNorm p a := by
  have hp : 0 < (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := Nat.le_of_dvd ha (pow_padicValNat_dvd (p:=p) (n:=a))
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast ha.ne'), padicValRat.of_nat,
    zpow_neg, zpow_natCast]
  exact (inv_le_inv₀ (by exact_mod_cast ha) (by positivity)).2 (by exact_mod_cast h)

private theorem norm_ratio_lower {p a n : ℕ} [Fact p.Prime] (ha : 0 < a)
    (hi : a ≤ 9*9^n) : (9*(9:ℚ)^n)⁻¹ ≤ padicNorm p a / localMax p n := by
  have low : (9*(9:ℚ)^n)⁻¹ ≤ (a:ℚ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by exact_mod_cast ha)).2 (by exact_mod_cast hi)
  exact (low.trans (inv_le_norm ha)).trans ((le_div_iff₀ (localMax_pos _ _)).2
    (mul_le_of_le_one_right (padicNorm.nonneg _) (localMax_le_one p n)))

theorem ratio_lower (n : ℕ) (v : Fin 3) (i : Fin ((offsets n).card+1)) :
    (9*(9:ℚ)^n)⁻¹ ≤ ratio n v i := by
  have hi : firstCoordinate n ≤ 9*9^n := le_trans (window_first_coordinate n).2.1
    (Nat.mul_le_mul_right _ (by decide))
  have hc (j : Fin ((offsets n).card+1)) : coordinate n j ≤ 9*9^n :=
    (coordinate_le_first _ _).trans hi
  fin_cases v
  · change _ ≤ (coordinate n i:ℚ)/firstCoordinate n
    apply (le_div_iff₀ (by exact_mod_cast first_pos n)).2
    calc _ ≤ (9*(9:ℚ)^n)⁻¹*(9*9^n) := mul_le_mul_of_nonneg_left
              (by exact_mod_cast hi) (by positivity)
         _ = 1 := inv_mul_cancel₀ (by positivity)
         _ ≤ (coordinate n i:ℚ) := by exact_mod_cast coordinate_pos n i
  · change _ ≤ formTwo n i/localMax 2 n
    refine Fin.cases ?_ (fun j => norm_ratio_lower (coordinate_pos n j.succ) (hc j.succ)) i
    change _ ≤ padicNorm 2 (∑ j, coordinate n j : ℕ)/localMax 2 n
    rw [sum_coordinates]
    obtain ⟨hlo,hual⟩ := scaled_bounds (2*n)
    have hpow : (3:ℕ)^(2*n) = 9^n := by rw [pow_mul]; norm_num
    rw [hpow] at hlo hual
    apply norm_ratio_lower
    · exact lt_of_lt_of_le (by positivity) hlo
    · exact (le_trans (Nat.le_add_right _ _) hual).trans
        (Nat.mul_le_mul_right _ (by decide))
  · exact norm_ratio_lower (coordinate_pos n i) (hc i)

theorem ratio_pos (n : ℕ) (v : Fin 3) (i : Fin ((offsets n).card+1)) :
    0 < ratio n v i := lt_of_lt_of_le (by positivity) (ratio_lower n v i)

theorem ratio_product_eq (n : ℕ) :
    (∏ v : Fin 3, ∏ i, ratio n v i) = normalizedProduct n := by
  rw [Finset.prod_comm]
  unfold normalizedProduct
  apply Finset.prod_congr rfl
  intro i _
  simp [Fin.prod_univ_succ, ratio, mul_assoc]

#print axioms sum_coordinates
#print axioms height_lower
#print axioms normalized_product_saving
#print axioms ratio_lower
#print axioms ratio_product_eq
#print axioms localMax_other_prime

end Antihydra.QuantitativeArithmetic
