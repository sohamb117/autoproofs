import conjectures.Rule164.SingleDefect
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset

noncomputable section
namespace Autoproofs.Rule164
open Finset Polynomial
open scoped Polynomial

/-- The word has a zero precisely at the sites in S. Values outside the cone are immaterial. -/
def configuration (S : Finset ℤ) : Config := fun i => decide (i ∉ S)

def offCount (t m : ℕ) := (((coneSites t).powersetCard m).filter
  (fun S => run (configuration S) t 0=false)).card

/-- Exact Bernoulli density polynomial in the initial probability X of a zero. -/
def densityPolynomial (t : ℕ) : ℝ[X] :=
  1 - ∑ m ∈ range (2*t+2), X^m * (C (offCount t m : ℝ)*(1-X)^(2*t+1-m))

private theorem ones (t : ℕ) : run (configuration ∅) t = fun _ => true := by
  induction t with
  | zero => funext i; simp [run,configuration]
  | succ t ih => funext i; simp [run,ih,update,gate]

private theorem count_zero (t : ℕ) : offCount t 0=0 := by
  rw [offCount,powersetCard_zero,filter_singleton]
  simp [ones]

private theorem count_one (t : ℕ) : offCount t 1=sensitivity t := by
  rw [offCount,powersetCard_one,filter_map,card_map,← single_count]
  congr 1
  apply filter_congr
  intro i _
  have h : configuration {i}=seed i := by funext j; simp [configuration,seed]
  simp [h]

theorem boundary_coefficients (t : ℕ) :
    (densityPolynomial t).coeff 0=1 ∧ (densityPolynomial t).coeff 1= -(sensitivity t:ℝ) := by
  let term := fun m : ℕ => (X:ℝ[X])^m * (C (offCount t m : ℝ)*(1-X)^(2*t+1-m))
  have zero : term 0=0 := by simp [term,count_zero]
  have a : ∀ i, (term i).coeff 0=0 := by
    intro i; cases i with
    | zero => simp [zero]
    | succ i => simp [term,coeff_X_pow_mul']
  have b : ∑ m ∈ range (2*t+2), (term m).coeff 1 = (sensitivity t:ℝ) := by
    rw [sum_eq_single 1]
    · simp [term,coeff_X_pow_mul',count_one,coeff_zero_eq_eval_zero]
    · intro j _ hj
      by_cases h : j=0
      · simp [h,zero]
      · simp [term,coeff_X_pow_mul',show ¬j≤1 by omega]
    · simp
  change (1-∑ m ∈ range (2*t+2), term m).coeff 0=1 ∧
    (1-∑ m ∈ range (2*t+2), term m).coeff 1=_
  simp only [coeff_sub,finset_sum_coeff,a,b,sum_const_zero,sub_zero]
  simp [coeff_one]

/-- No finite linear combination of these shifted responses can be eventually constant
unless every coefficient vanishes. -/
theorem sensitivity_independent (d T : ℕ) (a : Fin d → ℝ) (b : ℝ)
    (h : ∀ n≥T, ∑ i, a i * (sensitivity (n+i):ℝ)=b) : ∀ i, a i=0 := by
  classical
  by_contra! hne
  let S := univ.filter (fun j => a j ≠ 0)
  have ne : S.Nonempty := by obtain ⟨i,hi⟩ := hne; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := S.min' ne
  have hj : a j≠0 := (mem_filter.mp (min'_mem S ne)).2
  let k := T+d+2
  let v := 2^k
  have hv : T+d+1<v := by have z : k<2^k := Nat.lt_two_pow_self; dsimp [k,v] at *; omega
  have e : 2^(k+1)=2*v := by dsimp [v]; rw [pow_succ,mul_comm]
  let n := v-1-j.val
  let m := 2*v-1-j.val
  have hz : ∑ i, (a i * (sensitivity (n+i):ℝ) - a i * (sensitivity (m+i):ℝ))=0 := by
    rw [sum_sub_distrib,h n (by dsimp [n]; have := j.isLt; omega),
      h m (by dsimp [m]; have := j.isLt; omega),sub_self]
  rw [sum_eq_single j] at hz
  · have hn : n+j.val=2^k-1 := by change v-1-j.val+j.val=v-1; have := j.isLt; omega
    have hm : m+j.val=2^(k+1)-1 := by rw [e]; dsimp [m]; have := j.isLt; omega
    rw [hn,hm,sensitivity_spike,sensitivity_spike,e] at hz
    have vp : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
    change a j * (v:ℝ) - a j * ((2*v:ℕ):ℝ) = 0 at hz
    rw [Nat.cast_mul,Nat.cast_ofNat] at hz
    have impossible : a j*(v:ℝ)=0 := by linarith
    exact (mul_ne_zero hj vp.ne') impossible
  · intro i _ hij
    by_cases early : i < j
    · have ai : a i=0 := by
        by_contra hn
        have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,hn⟩
        have : j ≤ i := min'_le S i hi
        exact (not_le_of_gt early) this
      simp [ai]
    let s := i.val-j.val-1
    have lt : s<v := by dsimp [s]; have := i.isLt; omega
    have ord : j.val < i.val := by change ¬ i.val < j.val at early; have : i.val≠j.val := fun he => hij (Fin.ext he); omega
    have hn : n+i.val=2^k+s := by change v-1-j.val+i.val=v+s; dsimp [s]; have := j.isLt; omega
    have hm : m+i.val=2^(k+1)+s := by rw [e]; dsimp [m,s]; have := j.isLt; omega
    rw [hn,hm,sensitivity_jump _ _ lt,sensitivity_jump _ _ (by rw [e]; omega),sub_self]
  · simp

/-- There is no uniform, finite-order, eventual recurrence with polynomial
coefficients in the initial bias which are constant in time. -/
theorem no_polynomial_recurrence (d T : ℕ) (A : Fin d → ℝ[X])
    (h : ∀ n≥T, ∑ i, A i * densityPolynomial (n+i)=0) : ∀ i, A i=0 := by
  classical
  by_contra! hne
  have exists_coeff : ∃ m : ℕ, ∃ i, (A i).coeff m≠0 := by
    obtain ⟨j,hj⟩ := hne
    by_contra! empty
    exact hj (Polynomial.ext (fun n => by simp [empty n j]))
  let m := Nat.find exists_coeff
  have divides (i : Fin d) : X^m ∣ A i := by
    apply X_pow_dvd_iff.mpr
    intro r hr
    by_contra e
    exact (Nat.find_min exists_coeff hr) ⟨i,e⟩
  choose B hB using divides
  have primitive : ∃ i, (B i).coeff 0≠0 := by
    obtain ⟨i,hi⟩ := Nat.find_spec exists_coeff
    refine ⟨i,?_⟩
    change (A i).coeff m≠0 at hi
    rw [hB i] at hi
    simpa only [coeff_X_pow_mul',le_refl,if_true,Nat.sub_self] using hi
  have rel (n : ℕ) (hn : T≤n) : ∑ i, B i * densityPolynomial (n+i)=0 := by
    have base := h n hn
    simp_rw [hB,mul_assoc] at base
    rw [← mul_sum] at base
    exact (mul_eq_zero.mp base).resolve_left (pow_ne_zero _ X_ne_zero)
  have affine (n : ℕ) (hn : T≤n) :
      ∑ i, (B i).coeff 0*(sensitivity (n+i):ℝ) = ∑ i, (B i).coeff 1 := by
    have eqn := congrArg (fun p : ℝ[X] => p.coeff 1) (rel n hn)
    simp only [finset_sum_coeff,mul_coeff_one,(boundary_coefficients _).1,
      (boundary_coefficients _).2,mul_one,mul_neg,sum_add_distrib,sum_neg_distrib,coeff_zero] at eqn
    linarith
  obtain ⟨i,hi⟩ := primitive
  exact hi (sensitivity_independent d T _ _ affine i)

end Autoproofs.Rule164
