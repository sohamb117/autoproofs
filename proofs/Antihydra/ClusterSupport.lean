import proofs.Antihydra.ClusterPrefix
import proofs.Antihydra.ClusterGrowth
import proofs.Antihydra.ClusterEF

namespace Antihydra.ClusterSupport

open Finset ClusterArithmetic ClusterPrefix ClusterPrinciple
open private norm_pow norm_two_three norm_three_three norm_nat_le n_two_pow whole_two
  from proofs.Antihydra.Subspace

/-- Partition of the actual even times in [0,2n). Each piece is measured
    by its last absolute time minus its first, irrespective of internal gaps. -/
structure Partition (n k : ℕ) where
  part : Fin k → Finset ℕ
  inhabited : ∀ i, (part i).Nonempty
  separate : (Set.univ : Set (Fin k)).PairwiseDisjoint part
  covers : univ.biUnion part = times n

variable {n k : ℕ}

private def firstTime (P : Partition n k) (i : Fin k) := (P.part i).min' (P.inhabited i)
private def lastTime (P : Partition n k) (i : Fin k) := (P.part i).max' (P.inhabited i)
def span (P : Partition n k) := ∑ i, (lastTime P i - firstTime P i)

private def big (n : ℕ) : ℕ := 6*3^(2*n)
private def tail (P : Partition n k) : Fin (k+1) → ℕ :=
  Fin.cases (3^(2*n)) (fun i => cluster n (P.part i))

private theorem isTime (P : Partition n k) (i : Fin k) {t : ℕ} (ht : t ∈ P.part i) :
    t ∈ times n := by rw [←P.covers]; exact mem_biUnion.mpr ⟨i,mem_univ _,ht⟩

private theorem inWindow (P : Partition n k) (i : Fin k) (t : ℕ) (ht : t ∈ P.part i) :
    t < 2*n := (mem_times.mp (isTime P i ht)).1

private theorem coordinateBounds (P : Partition n k) (i : Fin (k+1)) :
    0 < tail P i ∧ tail P i ≤ big n := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0 < 3^(2*n) ∧ 3^(2*n) ≤ 6*3^(2*n)
    exact ⟨by positivity, by omega⟩
  · have h := cluster_ratio_upper n (P.part j) (P.inhabited j) (inWindow P j)
    let a := firstTime P j
    have hp : 2^a ≤ 3^a := Nat.pow_le_pow_left (by decide) a
    have b : cluster n (P.part j)*3^a ≤ 3^(2*n)*3^a :=
      h.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (3^(2*n)) hp)
    have c : cluster n (P.part j) ≤ 3^(2*n) := Nat.le_of_mul_le_mul_right b (by positivity)
    exact ⟨cluster_pos _ _ (P.inhabited j),c.trans (by unfold big; omega)⟩

private theorem total (P : Partition n k) : big n + ∑ i, tail P i = OrbitWindow.scaled (2*n) := by
  have h := prefix_identity n
  unfold cluster at h
  rw [←P.covers,Finset.sum_biUnion (by simpa using P.separate)] at h
  rw [Fin.sum_univ_succ]
  change 6*3^(2*n)+(3^(2*n)+∑ i, cluster n (P.part i))=_
  change 7*3^(2*n)+(∑ i, cluster n (P.part i))=_ at h
  omega

private theorem unit_defect (n : ℕ) : defect (3^(2*n)) = 1 := by
  unfold defect
  push_cast
  rw [norm_pow,norm_pow,norm_two_three,norm_three_three,one_pow,mul_one,inv_pow]
  exact mul_inv_cancel₀ (by positivity)

private theorem defects (P : Partition n k) :
    (∏ i, defect (tail P i)) ≤ (3:ℚ)^(span P+k) := by
  rw [Fin.prod_univ_succ]
  change defect (3^(2*n))*∏ i,defect (cluster n (P.part i)) ≤ _
  rw [unit_defect,one_mul]
  calc
    _ ≤ ∏ i, (3:ℚ)^(lastTime P i - firstTime P i + 1) := by
      apply prod_le_prod
      · intro i _
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (padicNorm.nonneg _)) (padicNorm.nonneg _)
      · intro i _
        rw [defect,cluster_product n _ (P.inhabited i) (inWindow P i)]
        have h := (cluster_spec n _ (P.inhabited i) (inWindow P i)).2.2.2.1
        exact_mod_cast (Nat.le_add_right _ _).trans h
    _ = _ := by rw [prod_pow_eq_pow_sum,sum_add_distrib]; simp [span]

private theorem bigAtThree (n : ℕ) : (big n:ℚ)*padicNorm 3 (big n) ≤ 6 := by
  unfold big
  push_cast
  rw [padicNorm.mul,norm_pow,norm_three_three,inv_pow]
  have h : (3:ℚ)^(2*n) ≠ 0 := by positivity
  calc
    _ = 6*padicNorm 3 6 := by field_simp; ring
    _ ≤ 6*1 := mul_le_mul_of_nonneg_left (norm_nat_le 3 6) (by norm_num)
    _ = 6 := by ring

/-- The product saving depends on the sum of spans, regardless of the
    numbers of even times inside the individual clusters. -/
theorem product_bound (P : Partition n k) :
    rawProduct (big n) (tail P) ≤ (7*3^k:ℚ)*(3^(span P)/2^(2*n)) := by
  unfold rawProduct
  rw [←Nat.cast_sum,←Nat.cast_add,total]
  have htwo : padicNorm 2 (OrbitWindow.scaled (2*n)) ≤ ((2:ℚ)^(2*n))⁻¹ := by
    have h := whole_two n
    change padicNorm 2 (OrbitWindow.scaled (2*n)) ≤ ((4:ℚ)⁻¹)^n at h
    simpa only [show (4:ℚ)=2^2 by norm_num,←inv_pow,←pow_mul,inv_pow] using h
  have prodnon : 0 ≤ ∏ i, defect (tail P i) := Finset.prod_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (padicNorm.nonneg _)) (padicNorm.nonneg _))
  have h₁ := mul_le_mul (bigAtThree n) htwo (padicNorm.nonneg _) (by norm_num : (0:ℚ)≤6)
  calc
    _ ≤ (6*((2:ℚ)^(2*n))⁻¹)*3^(span P+k) := mul_le_mul h₁ (defects P) prodnon (by positivity)
    _ ≤ _ := by rw [pow_add,div_eq_mul_inv]; nlinarith only [show (0:ℚ) ≤ 3^k*3^(span P)*((2:ℚ)^(2*n))⁻¹ by positivity]

/-- A uniform bound on the coordinate ratio forces the cluster to begin
    within a bounded number of rounds of the origin. -/
private theorem start_le (P : Partition n k) (i : Fin k) (A : ℕ)
    (h : big n ≤ A*cluster n (P.part i)) : firstTime P i ≤ A := by
  let a := firstTime P i
  let T := 3^(2*n)
  have h₁ := cluster_ratio_upper n _ (P.inhabited i) (inWindow P i)
  have hz : (6*3^a)*T ≤ (A*2^a)*T := by
    calc (6*3^a)*T = big n*3^a := by dsimp [big,T]; ring
         _ ≤ (A*cluster n (P.part i))*3^a := Nat.mul_le_mul_right _ h
         _ = A*(cluster n (P.part i)*3^a) := Nat.mul_assoc _ _ _
         _ ≤ A*(2^a*T) := Nat.mul_le_mul_left _ h₁
         _ = _ := (Nat.mul_assoc _ _ _).symm
  have h₂ : 6*3^a ≤ A*2^a := Nat.le_of_mul_le_mul_right hz (by dsimp [T]; positivity)
  have hl := n_two_pow a
  have ha : (a+2)*2^a ≤ A*2^a := hl.trans (by omega)
  have h₃ := Nat.le_of_mul_le_mul_right ha (by positivity)
  change a ≤ A
  omega

/-- For each fixed number of clusters, a proportion below log_3(2) of the
    prefix length eventually cannot cover its even times. The sole external
    input in this theorem is the stated positive-coordinate gap principle. -/
theorem cover_span_of_gap (G : PositiveCoordinateGap) (k p q : ℕ)
    (hq : 0 < q) (slope : (3:ℕ)^p < 2^q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P : Partition n k, p*(2*n) < q*span P := by
  obtain ⟨m,hm,N₁,h₁⟩ := ClusterGrowth.saving hq slope k
  obtain ⟨A,hA⟩ := G (k+1) m (Nat.succ_pos _) hm
  obtain ⟨N₂,h₂⟩ := ClusterGrowth.last_barrier slope (8*3^(A+1))
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro n hn P
  by_contra! short
  have hsmall := h₁ (2*n) (by omega) (span P) short
  have pn : 0 ≤ rawProduct (big n) (tail P) := by
    unfold rawProduct
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (padicNorm.nonneg _)) (padicNorm.nonneg _))
      (Finset.prod_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (padicNorm.nonneg _)) (padicNorm.nonneg _)))
  have saving : rawProduct (big n) (tail P)^m*(big n:ℚ) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pn (product_bound P) m) (Nat.cast_nonneg _))
    simpa only [big,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hsmall
  have all := hA (big n) (tail P) (by unfold big; positivity) (coordinateBounds P)
    ⟨0,0,2*n,by simp [tail]⟩ saving
  have ht := times_nonempty (n:=n) (by omega)
  let last := (times n).max' ht
  have mem : last ∈ univ.biUnion P.part := P.covers.symm ▸ ((times n).max'_mem ht)
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
  have near := start_le P i A (all i.succ)
  have ls : last ≤ lastTime P i := (P.part i).le_max' last hi
  have rad : lastTime P i-firstTime P i ≤ span P :=
    single_le_sum (fun j _ => Nat.zero_le (lastTime P j - firstTime P j)) (mem_univ i)
  have hls : last+1 ≤ (A+1)+span P := by omega
  have lastBound := last_even_bound n ht
  have late : 2^(2*n) ≤ (8*3^(A+1))*3^(span P) := by
    calc 2^(2*n) ≤ 8*3^(last+1) := lastBound
         _ ≤ 8*3^((A+1)+span P) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hls)
         _ = _ := by rw [pow_add,Nat.mul_assoc]
  exact h₂ (2*n) (by omega) (span P) short late

/-- Every seed-specific implication is proved here. The input is the generic
    variable-exponent specialization of Evertse--Ferretti, Corollary 1.3. -/
theorem cover_span_of_EvertseFerretti (E : ClusterEF.VariableExponentTheorem) (k p q : ℕ)
    (hq : 0 < q) (slope : (3:ℕ)^p < 2^q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P : Partition n k, p*(2*n) < q*span P :=
  cover_span_of_gap (ClusterEF.positiveCoordinateGap_of_EvertseFerretti E) k p q hq slope

#print axioms cover_span_of_EvertseFerretti
#print axioms product_bound
#print axioms cover_span_of_gap

end Antihydra.ClusterSupport
