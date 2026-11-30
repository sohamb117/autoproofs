import proofs.Antihydra.QuantitativeEF
import proofs.Antihydra.ClusterPrinciple

namespace Antihydra.ClusterGapArithmetic

open Finset QuantitativeEF QuantitativeRounding
open private sumAtTwo from proofs.Antihydra.QuantitativeEF
open private norm_sum_le from proofs.Antihydra.QuantitativeArithmetic

/-- The prime-to-six factor of a positive integer is at least one. -/
theorem one_le_defect {y : ℕ} (hy : 0 < y) :
    1 ≤ (y:ℚ)*padicNorm 2 y*padicNorm 3 y := by
  have cop := ((by decide : Nat.Coprime 2 3).pow_left (padicValNat 2 y)).pow_right
    (padicValNat 3 y)
  have h := Nat.le_of_dvd hy (cop.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd)
  have hne : (y:ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [padicNorm.eq_zpow_of_nonzero hne,padicValRat.of_nat,zpow_neg,zpow_natCast,
    Nat.cast_ofNat]
  rw [←div_eq_mul_inv,←div_eq_mul_inv,div_div,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

variable {k : ℕ} (x : Fin (k+1) → ℕ)

theorem norm_le_max (p : ℕ) (i : Fin (k+1)) :
    padicNorm p (x i) ≤ finiteMax p x :=
  Finset.le_sup' (fun j => padicNorm p (x j)) (Finset.mem_univ i)

theorem finiteMax_pos (hx : ∀ i, 0 < x i) (p : ℕ) [Fact p.Prime] :
    0 < finiteMax p x := by
  have ne : (x 0:ℚ) ≠ 0 := by exact_mod_cast (hx 0).ne'
  exact (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero ne).symm).trans_le
    (norm_le_max x p 0)

theorem finiteMax_le_one (p : ℕ) [Fact p.Prime] : finiteMax p x ≤ 1 := by
  apply Finset.sup'_le
  intro i _
  exact padicNorm.of_nat _

theorem height_pos (hx : ∀ i, 0 < x i) : 0 < projectiveHeight x :=
  mul_pos (mul_pos (by exact_mod_cast hx 0) (finiteMax_pos x hx 2)) (finiteMax_pos x hx 3)

theorem height_le_first (hx : ∀ i, 0 < x i) : projectiveHeight x ≤ (x 0:ℚ) := by
  exact (mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg _) (finiteMax_pos x hx 2).le) (finiteMax_le_one x 3)).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (finiteMax_le_one x 2))

/-- Every coordinate controls the size of the first coordinate through projective height. -/
theorem coordinate_bound (hx : ∀ i, 0 < x i) (i : Fin (k+1)) :
    (x 0:ℚ) ≤ projectiveHeight x*(x i:ℚ) := by
  have h : (1:ℚ) ≤ (x i:ℚ)*finiteMax 2 x*finiteMax 3 x :=
    (one_le_defect (hx i)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_max x 2 i) (Nat.cast_nonneg _))
        (norm_le_max x 3 i) (padicNorm.nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (finiteMax_pos x hx 2).le))
  calc (x 0:ℚ) = (x 0:ℚ)*1 := by ring
       _ ≤ (x 0:ℚ)*((x i:ℚ)*finiteMax 2 x*finiteMax 3 x) :=
         mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
       _ = _ := by unfold projectiveHeight; ring

private theorem sum_norm_le (hx : ∀ i, 0 < x i) (p : ℕ) [Fact p.Prime] :
    padicNorm p (∑ i, x i : ℕ) ≤ finiteMax p x := by
  rw [Nat.cast_sum]
  exact norm_sum_le p univ _ _ (finiteMax_pos x hx p).le (fun i _ => norm_le_max x p i)

theorem ratio_le_one (hx : ∀ i, 0 < x i) (hmax : ∀ i, x i ≤ x 0)
    (i : Index (k+1)) : localRatio x i ≤ 1 := by
  obtain ⟨v,i⟩ := i
  fin_cases v
  · exact (div_le_one (by exact_mod_cast hx 0)).2 (by exact_mod_cast hmax i)
  · change sumAtTwo x i / finiteMax 2 x ≤ 1
    apply (div_le_one (finiteMax_pos x hx 2)).2
    exact Fin.cases (sum_norm_le x hx 2) (fun j => norm_le_max x 2 j.succ) i
  · exact (div_le_one (finiteMax_pos x hx 3)).2 (norm_le_max x 3 i)

/-- If y is a coordinate or the sum of all coordinates then its size is at
    most dB. Bounding the other prime's norm by its local maximum gives
    the lower bound for either normalized finite-place form. -/
private theorem value_bounds (hx : ∀ i, 0 < x i) (hH : ((k+1:ℕ):ℚ) ≤ projectiveHeight x)
    (y : ℕ) (hy : 0 < y) (hb : y ≤ (k+1)*x 0)
    (h₂ : padicNorm 2 y ≤ finiteMax 2 x) (h₃ : padicNorm 3 y ≤ finiteMax 3 x) :
    (projectiveHeight x ^ 2)⁻¹ ≤ padicNorm 2 y / finiteMax 2 x ∧
    (projectiveHeight x ^ 2)⁻¹ ≤ padicNorm 3 y / finiteMax 3 x := by
  have hp := height_pos x hx
  have hpr := one_le_defect hy
  have lower (u v M N : ℚ) (hu : 0 ≤ u) (hM : 0 < M) (hN : 0 ≤ N)
      (hle : v ≤ N) (prod : 1 ≤ (y:ℚ)*u*v)
      (height_eq : projectiveHeight x = (x 0:ℚ)*M*N) :
      (projectiveHeight x ^ 2)⁻¹ ≤ u/M := by
    apply (inv_le_iff_one_le_mul₀ (pow_pos hp _)).2
    calc 1 ≤ (y:ℚ)*u*v := prod
         _ ≤ (((k+1:ℕ):ℚ)*(x 0:ℚ))*u*N :=
           (mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg _) hu)).trans
             (mul_le_mul_of_nonneg_right
               (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hu) hN)
         _ = (u/M)*(((k+1:ℕ):ℚ)*projectiveHeight x) := by
           rw [height_eq]
           field_simp
           ring
         _ ≤ (u/M)*projectiveHeight x^2 := by
           rw [pow_two]
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH hp.le)
             (div_nonneg hu hM.le)
  constructor
  · exact lower _ _ _ _ (padicNorm.nonneg _) (finiteMax_pos x hx 2)
      (finiteMax_pos x hx 3).le h₃ hpr rfl
  · apply lower _ _ _ _ (padicNorm.nonneg _) (finiteMax_pos x hx 3)
      (finiteMax_pos x hx 2).le h₂
    · simpa only [mul_right_comm] using hpr
    · unfold projectiveHeight
      ring

/-- For height at least the dimension every normalized local form value lies
    in [H⁻²,1]. The estimate holds for every positive integer vector. -/
theorem ratio_bounds (hx : ∀ i, 0 < x i) (hmax : ∀ i, x i ≤ x 0)
    (hH : ((k+1:ℕ):ℚ) ≤ projectiveHeight x) (i : Index (k+1)) :
    (projectiveHeight x^2)⁻¹ ≤ localRatio x i ∧ localRatio x i ≤ 1 := by
  refine ⟨?_, ratio_le_one x hx hmax i⟩
  have hp := height_pos x hx
  have one : (1:ℚ) ≤ projectiveHeight x :=
    le_trans (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))) hH
  have hi (j : Fin (k+1)) : x j ≤ (k+1)*x 0 :=
    (hmax j).trans (by simpa using Nat.mul_le_mul_right (x 0) (Nat.succ_le_succ (Nat.zero_le k)))
  have coords (j : Fin (k+1)) := value_bounds x hx hH _ (hx j) (hi j)
    (norm_le_max x 2 j) (norm_le_max x 3 j)
  obtain ⟨v,j⟩ := i
  fin_cases v
  · change _ ≤ (x j:ℚ)/(x 0:ℚ)
    apply (inv_le_iff_one_le_mul₀ (pow_pos hp _)).2
    calc 1 ≤ ((x j:ℚ)/(x 0:ℚ))*projectiveHeight x := by
          rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hx 0),one_mul,mul_comm]
          exact coordinate_bound x hx j
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (by rw [pow_two]; exact le_mul_of_one_le_right hp.le one) (by positivity)
  · change _ ≤ sumAtTwo x j / finiteMax 2 x
    refine Fin.cases ?_ (fun s => (coords s.succ).1) j
    apply (value_bounds x hx hH (∑ i, x i) (Finset.sum_pos (fun i _ => hx i) univ_nonempty)
      ?_ (sum_norm_le x hx 2) (sum_norm_le x hx 3)).1
    simpa using Finset.sum_le_card_nsmul univ x (x 0) (fun i _ => hmax i)
  · exact (coords j).2

theorem ratio_pos (hx : ∀ i, 0 < x i) (i : Index (k+1)) : 0 < localRatio x i := by
  have positive (p : ℕ) [Fact p.Prime] (y : ℕ) (hy : 0 < y) : 0 < padicNorm p y :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by exact_mod_cast hy.ne')).symm
  obtain ⟨v,j⟩ := i
  fin_cases v
  · exact div_pos (by exact_mod_cast hx j) (by exact_mod_cast hx 0)
  · change 0 < sumAtTwo x j / finiteMax 2 x
    apply div_pos _ (finiteMax_pos x hx 2)
    exact Fin.cases (positive 2 _ (Finset.sum_pos (fun i _ => hx i) univ_nonempty))
      (fun s => positive 2 _ (hx s.succ)) j
  · exact div_pos (positive 3 _ (hx j)) (finiteMax_pos x hx 3)

/-- Product of the normalized forms at all three places. -/
theorem ratio_product (B : ℕ) (w : Fin k → ℕ) :
    let x : Fin (k+1) → ℕ := Fin.cases B w
    (∏ i, localRatio x i) = ClusterPrinciple.rawProduct B w / projectiveHeight x^(k+1) := by
  let x : Fin (k+1) → ℕ := Fin.cases B w
  change (∏ i, localRatio x i) = _ / projectiveHeight x^(k+1)
  let f (j : Fin (k+1)) : ℚ := (x j:ℚ) * sumAtTwo x j * padicNorm 3 (x j)
  have prod_eq : (∏ i, localRatio x i) = ∏ j, f j / projectiveHeight x := by
    rw [← Finset.univ_product_univ, Finset.prod_product, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    simp [Fin.prod_univ_succ, localRatio, f, projectiveHeight, div_eq_mul_inv]
    ring
  rw [prod_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fin.prod_univ_succ]
  have sx : (∑ j, x j : ℕ) = B + ∑ j, w j := by simp [Fin.sum_univ_succ, x]
  change (B:ℚ) * padicNorm 2 (∑ j, x j : ℕ) * padicNorm 3 B *
      (∏ i, (w i : ℚ)*padicNorm 2 (w i)*padicNorm 3 (w i)) = _
  rw [sx,Nat.cast_add,Nat.cast_sum]
  unfold ClusterPrinciple.rawProduct ClusterPrinciple.defect
  ring

#print axioms ratio_product
#print axioms coordinate_bound
#print axioms ratio_bounds

end Antihydra.ClusterGapArithmetic
