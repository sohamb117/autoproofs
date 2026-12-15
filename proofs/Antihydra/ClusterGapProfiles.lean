import proofs.Antihydra.QuantitativeRounding
import Mathlib.Tactic.FieldSimp

namespace Antihydra.ClusterGapProfiles

open Finset QuantitativeRounding

/-- Any integer total up to the available sum can be distributed among the
    same bins without exceeding any individual capacity. -/
private theorem allocate {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    (T : ℕ) (h : T ≤ ∑ i ∈ S, f i) :
    ∃ g : ι → ℕ, (∀ i, g i ≤ f i) ∧ ∑ i ∈ S, g i = T := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.sum_empty,Nat.le_zero] at h
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [h]⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi] at h
    let v := min T (f i)
    have hv : T-v ≤ ∑ j ∈ S, f j := by dsimp [v]; omega
    obtain ⟨g,hg,hs⟩ := ih _ hv
    refine ⟨Function.update g i v,?_,?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
        exact min_le_right _ _
      · simpa [Function.update_of_ne e] using hg j
    · rw [Finset.sum_insert hi,Function.update_self]
      have eq : ∑ j ∈ S, Function.update g i v j = ∑ j ∈ S, g j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (by rintro rfl; exact hi hj) _ _
      rw [eq,hs]
      dsimp [v]
      omega

def denom (d m : ℕ) := 6*d*m
def mass (d m : ℕ) := denom d m*d+3*d
abbrev Profile (d m : ℕ) := Index d → Fin (mass d m+1)

noncomputable def exponent {d m : ℕ} (p : Profile d m) (i : Index d) : ℝ :=
  -((p i).val : ℝ)/(denom d m : ℝ)

theorem exponent_nonpos {d m : ℕ} (p : Profile d m) (i : Index d) : exponent p i ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by simp) (Nat.cast_nonneg _)

/-- Round each available negative exponent down in magnitude. Choosing
    precisely the required number of grid units leaves a gain of 1/(2m).
    This works even when individual input scores have no fixed lower bound. -/
theorem profile_exists {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (s : Index d → ℝ)
    (nonpos : ∀ i, s i ≤ 0) (small : (∑ i, s i) ≤ -(d:ℝ)-1/(m:ℝ)) :
    ∃ p : Profile d m, (∀ i, s i ≤ exponent p i) ∧
      (∑ i, exponent p i) = -(d:ℝ)-1/(2*(m:ℝ)) := by
  let D := denom d m
  have pos : 0 < (D:ℝ) := by dsimp [D,denom]; positivity
  have mpos : 0 < (m:ℝ) := by exact_mod_cast hm
  let f (i : Index d) := ⌊(-s i)*(D:ℝ)⌋₊
  have available : mass d m ≤ ∑ i, f i := by
    have floor := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (Nat.lt_floor_add_one ((-s i)*(D:ℝ))).le)
    change ∑ i, (-s i)*(D:ℝ) ≤ ∑ i, ((f i:ℝ)+1) at floor
    simp only [←Finset.sum_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at floor
    have scaled := mul_le_mul_of_nonneg_right small pos.le
    have cancel : (1/(m:ℝ))*(D:ℝ) = 6*d := by
      dsimp [D,denom]
      push_cast
      field_simp
    have h : (D:ℝ)*d+3*d ≤ ∑ i, (f i:ℝ) := by
      rw [sub_mul,cancel] at scaled
      linarith
    unfold mass
    exact_mod_cast h
  obtain ⟨g,cap,tot⟩ := allocate Finset.univ f (mass d m) available
  have gle (i : Index d) : g i ≤ mass d m := by
    rw [←tot]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let p : Profile d m := fun i => ⟨g i,Nat.lt_succ_of_le (gle i)⟩
  refine ⟨p,?_,?_⟩
  · intro i
    change s i ≤ -(g i:ℝ)/(D:ℝ)
    have h : (g i:ℝ) ≤ (-s i)*(D:ℝ) := (by exact_mod_cast cap i : (g i:ℝ) ≤ f i).trans
      (Nat.floor_le (mul_nonneg (neg_nonneg.mpr (nonpos i)) pos.le))
    exact (le_div_iff₀ pos).mpr (by linarith)
  · change (∑ i, -(g i:ℝ)/(D:ℝ)) = _
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    rw [←div_eq_mul_inv,Finset.sum_neg_distrib,←Nat.cast_sum,tot]
    unfold mass
    change -((D*d+3*d : ℕ):ℝ)/(D:ℝ) = _
    have half : (1/(2*(m:ℝ)))*(D:ℝ) = 3*d := by
      dsimp [D,denom]
      push_cast
      field_simp
      ring
    apply (div_eq_iff pos.ne').2
    push_cast
    rw [div_eq_mul_inv] at half
    rw [sub_mul,half]
    ring

#print axioms profile_exists

end Antihydra.ClusterGapProfiles
