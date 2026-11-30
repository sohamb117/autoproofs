import proofs.Antihydra.MahlerHyperplanes
import Mathlib.RingTheory.Algebraic.Defs

namespace Antihydra.MahlerMatching

open Finset MahlerOrbit

/-- Archimedean algebraic coefficient and pure 2,3-unit coordinates in the
    S-adic Subspace Theorem. At infinity replace the last coordinate by
    θ * (Σ cᵢ Uᵢ) - Z, keeping the Uᵢ forms. Finite-place forms are the
    coordinates. In the usual product the pure coordinates contribute one
    and |Z|₃ ≤ 1. Clear denominators of the finite list of rational
    hyperplanes and bound the absolute values of all their coefficients.
    The premise is stronger than the usual product bound with ε=1/L. -/
def AlgebraicRealSubspace : Prop :=
  ∀ θ : ℝ, IsAlgebraic ℚ θ → ∀ (d L : ℕ), 0 < d → 0 < L → ∀ c : Fin d → ℚ,
    ∃ B : ℕ, ∀ (U : Fin d → ℕ) (Z H : ℕ),
      (∀ i, ∃ a b : ℕ, U i = 2^a*3^b) → (∀ i, U i ≤ H) → Z ≤ H →
      (|θ*(∑ i, (c i:ℝ)*(U i:ℝ))-(Z:ℝ)| * (padicNorm 2 Z:ℝ))^L*H ≤ 1 →
      ∃ (a : Fin d → ℤ) (b : ℤ), ((∃ i, a i ≠ 0) ∨ b ≠ 0) ∧
        (∀ i, (a i).natAbs ≤ B) ∧ b.natAbs ≤ B ∧ (∑ i, a i*(U i:ℤ))+b*(Z:ℤ)=0

private theorem budget {i m k D : ℕ} (hm : 0 < m) (slope : i+m ≤ D*k)
    (h : Match i (i+m) k) :
    (|xi*((firstCoord (i+m):ℝ)-(secondCoord i m:ℝ)) - (thirdCoord i (i+m):ℝ)| *
      (padicNorm 2 (thirdCoord i (i+m)):ℝ))^(D+2)*(8*3^(i+m):ℝ) ≤ 1 := by
  have hk : 0 < k := by
    cases k with
    | zero => simp only [Nat.mul_zero] at slope; omega
    | succ k => omega
  have hpow : i+m+2 ≤ k*(D+2) := by nlinarith only [slope,hk]
  have p := matching_product h
  have prodnonneg : 0 ≤ |xi*((firstCoord (i+m):ℝ)-(secondCoord i m:ℝ)) -
      (thirdCoord i (i+m):ℝ)| * (padicNorm 2 (thirdCoord i (i+m)):ℝ) :=
    mul_nonneg (abs_nonneg _) (by exact_mod_cast padicNorm.nonneg _)
  calc _ ≤ ((1/3:ℝ)^k)^(D+2)*(8*3^(i+m)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ prodnonneg p.le _) (by positivity)
       _ ≤ (1/3:ℝ)^(i+m+2)*(8*3^(i+m)) := by
              rw [←pow_mul]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow) (by positivity)
       _ ≤ 1 := by
              rw [pow_add,one_div_pow]
              calc (1/3^(i+m)*(1/3:ℝ)^2)*(8*3^(i+m)) = 8/9 := by field_simp; ring
                   _ ≤ _ := by norm_num

private theorem fixed_lag (ST : AlgebraicRealSubspace) (al : IsAlgebraic ℚ xi) (D m : ℕ) :
    ∃ B : ℕ, ∀ i k : ℕ, 0 < m → i+m ≤ D*k → Match i (i+m) k → i+m ≤ B := by
  let c : Fin 1 → ℚ := fun _ => 1-(2/3:ℚ)^m
  obtain ⟨B,hB⟩ := ST xi al 1 (D+2) (by decide) (by omega) c
  refine ⟨B,?_⟩
  intro i k hm slope matchH
  let U : Fin 1 → ℕ := fun _ => firstCoord (i+m)
  have weight : (firstCoord (i+m):ℝ)*(2/3:ℝ)^m = (secondCoord i m:ℝ) := by
    simp only [firstCoord,secondCoord,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_add,div_pow]
    field_simp
    ring
  have form : (∑ t, (c t:ℝ)*(U t:ℝ)) = (firstCoord (i+m):ℝ)-(secondCoord i m:ℝ) := by
    simp only [c,U,Fin.sum_univ_one,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_div,
      Rat.cast_ofNat]
    linarith only [weight]
  have x := hB U (thirdCoord i (i+m)) (8*3^(i+m))
    (fun _ => ⟨0,i+m,by simp [U,firstCoord]⟩)
    (fun _ => by dsimp [U,firstCoord]; omega) (third_bounds hm).2
    (by rw [form]; exact_mod_cast budget hm slope matchH)
  obtain ⟨a,b,nz,cap,_,eq⟩ := x
  simp only [Fin.sum_univ_one,U] at eq
  apply (line_second_start hm matchH (a:=a 0) (b:=b) _ eq).trans (cap 0)
  rcases nz with ⟨t,ht⟩ | hb
  · exact Or.inl ((Subsingleton.elim t 0) ▸ ht)
  · exact Or.inr hb

/-- For an algebraic seed constant and any D, proportional word matches
    must start below a common (in general ineffective) bound. -/
theorem bounded_matching (ST : AlgebraicRealSubspace) (al : IsAlgebraic ℚ xi) (D : ℕ) :
    ∃ B : ℕ, ∀ i m k : ℕ, 0 < m → i+m ≤ D*k → Match i (i+m) k → i+m ≤ B := by
  classical
  let c : Fin 2 → ℚ := ![1,-1]
  obtain ⟨C,hC⟩ := ST xi al 2 (D+2) (by decide) (by omega) c
  choose B hb using fixed_lag ST al D
  refine ⟨∑ m ∈ range (3*C+1), B m,?_⟩
  intro i m k hm slope matchH
  let U : Fin 2 → ℕ := ![firstCoord (i+m),secondCoord i m]
  have pure (t : Fin 2) : ∃ a b : ℕ, U t = 2^a*3^b := by
    fin_cases t
    · exact ⟨0,i+m,by simp [U,firstCoord]⟩
    · exact ⟨m,i,by simp [U,secondCoord,Nat.mul_comm]⟩
  have size (t : Fin 2) : U t ≤ 8*3^(i+m) := by
    fin_cases t
    · dsimp [U,firstCoord]; omega
    · have u := Nat.mul_le_mul_left (3^i) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)
      change 3^i*2^m ≤ 8*3^(i+m)
      rw [pow_add]
      omega
  have form : (∑ t, (c t:ℝ)*(U t:ℝ)) = (firstCoord (i+m):ℝ)-(secondCoord i m:ℝ) := by
    simp [Fin.sum_univ_two,c,U,sub_eq_add_neg]
  obtain ⟨a,b,nz,cap,_,eq⟩ := hC U (thirdCoord i (i+m)) (8*3^(i+m))
    pure size (third_bounds hm).2 (by rw [form]; exact_mod_cast budget hm slope matchH)
  have ne : a 0≠0 ∨ a 1≠0 ∨ b≠0 := by
    rcases nz with ⟨t,ht⟩ | h
    · fin_cases t <;> tauto
    · tauto
  simp only [Fin.sum_univ_two,U,Matrix.cons_val_zero,Matrix.cons_val_one] at eq
  have lag := plane_lag hm matchH ne eq
  have c0 := cap 0
  have c1 := cap 1
  have inside : m ∈ range (3*C+1) := mem_range.mpr (by omega)
  exact (hb m i k hm slope matchH).trans (single_le_sum (fun z _ => Nat.zero_le (B z)) inside)

/-- Number of distinct length-k factors in the entire one-sided parity word. -/
def block (i k : ℕ) (t : Fin k) : Fin 2 := ⟨p (i+t.val),Nat.mod_lt _ (by decide)⟩

noncomputable def factors (k : ℕ) : Finset (Fin k → Fin 2) := by
  classical
  exact univ.filter (fun w => ∃ i : ℕ, block i k = w)

/-- Algebraicity forces factor complexity growing faster than every
    constant multiple of length. The exhibited factors all start between
    k and (D+1)k. -/
theorem factor_complexity (ST : AlgebraicRealSubspace) (al : IsAlgebraic ℚ xi) (D : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, D*k < (factors k).card := by
  classical
  obtain ⟨B,hB⟩ := bounded_matching ST al (D+1)
  refine ⟨B+1,?_⟩
  intro k hk
  let w (t : Fin (D*k+1)) := block (k+t.val) k
  have ordered {s t : Fin (D*k+1)} (st : s.val < t.val) (e : w s=w t) : False := by
    have hyp : Match (k+s.val) ((k+s.val)+(t.val-s.val)) k := by
      rw [show k+s.val+(t.val-s.val) = k+t.val by omega]
      intro u hu
      exact congrArg Fin.val (congrFun e ⟨u,hu⟩)
    have ht := t.isLt
    have hj : k+s.val+(t.val-s.val) ≤ (D+1)*k := by rw [Nat.add_mul]; omega
    have bound := hB (k+s.val) (t.val-s.val) k (by omega) hj hyp
    omega
  have inj : Function.Injective w := by
    intro s t e
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ordered lt e
    · exact ordered gt e.symm
  have sub : (univ.image w) ⊆ factors k := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,k+t.val,rfl⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at count
  omega

#print axioms factor_complexity
#print axioms bounded_matching

end Antihydra.MahlerMatching
