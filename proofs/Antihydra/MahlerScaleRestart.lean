import proofs.Antihydra.MahlerOptimalUpper

namespace Antihydra.MahlerScaleRestart

open Finset MahlerQuarter MahlerOrbit MahlerQuadratic
open MahlerOptimalUpper
open private correction_max terminal from proofs.Antihydra.MahlerOptimalUpper

private theorem switches_mono : Monotone switches := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [switches,sum_range_succ]
  exact Nat.le_add_right _ _

def increment (j : ℕ) := switches (2^(j+1))-switches (2^j)

def rare (j J r : ℕ) := (range J).filter (fun i => increment (j+i) ≤ r)

/-- The quantitative signed-window theorem on paper supplies an absolute B
    with this property, uniformly over all starting dyadic scales. -/
def ScaleBudget (B : ℕ) : Prop := ∀ j J r, (rare j J r).card ≤ B^(r+1)

private theorem telescope (j J : ℕ) :
    switches (2^j)+(∑ i ∈ range J, increment (j+i)) = switches (2^(j+J)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,←Nat.add_assoc,ih,increment]
    have m := switches_mono (show 2^(j+J) ≤ 2^(j+J+1) by rw [pow_succ]; omega)
    rw [←Nat.add_assoc j J 1]
    omega

private theorem excess (j J r B : ℕ) (budget : ScaleBudget B) :
    (J-B^(r+1))*(r+1) ≤ ∑ i ∈ range J, increment (j+i) := by
  let good := (range J).filter (fun i => ¬increment (j+i) ≤ r)
  have count := filter_card_add_filter_neg_card_eq_card (s:=range J) (fun i => increment (j+i) ≤ r)
  have rareCap := budget j J r
  change ((range J).filter (fun i => increment (j+i) ≤ r)).card ≤ B^(r+1) at rareCap
  change ((range J).filter (fun i => increment (j+i) ≤ r)).card+good.card=(range J).card at count
  rw [card_range] at count
  have card : J-B^(r+1) ≤ good.card := by omega
  calc
    _ ≤ good.card*(r+1) := Nat.mul_le_mul_right _ card
    _ = ∑ i ∈ good, (r+1) := by simp
    _ ≤ ∑ i ∈ good, increment (j+i) := by
      apply sum_le_sum
      intro i hi
      exact (Nat.lt_of_not_ge (mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ range J, increment (j+i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)

/-- Every restart interval containing these dyadic windows inherits the global
    counting estimate. The starting scale has no effect on the saving. -/
theorem interval_cap {T N j J B : ℕ} (budget : ScaleBudget B)
    (first : T ≤ 2^j) (last : 2^(j+J) ≤ N) (r : ℕ) :
    MahlerSharp.total (13/10) N < MahlerSharp.total (13/10) T + ((N:ℝ)-T) + 11.49 -
      0.21*((J-B^(r+1))*(r+1):ℕ) := by
  have middle : 2^j ≤ 2^(j+J) := Nat.pow_le_pow_right (by decide) (by omega)
  have tn := first.trans (middle.trans last)
  have sum := excess j J r B budget
  have end1 := switches_mono first
  have end2 := switches_mono last
  have tel := telescope j J
  have natBound : switches T+(J-B^(r+1))*(r+1) ≤ switches N := by omega
  have realBound : (switches T:ℝ)+((J-B^(r+1))*(r+1):ℕ) ≤ (switches N:ℝ) := by
    exact_mod_cast natBound
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le tn
  have bound := interval T n
  have d : f (T+n)-f T < 1 := by linarith only [(f_bounds (T+n)).2,(f_bounds T).1]
  have e := mul_lt_mul_of_pos_left d Real.pi_pos
  push_cast at realBound ⊢
  linarith only [bound,realBound,e,Real.pi_lt_d4,terminal (T+n),correction_max T]

/-- If the allowed number of exceptional scales is at most half of the
    interval, every remaining scale contributes at least r+1 switches. -/
theorem half_interval {T N j J B : ℕ} (budget : ScaleBudget B)
    (first : T ≤ 2^j) (last : 2^(j+J) ≤ N) (r : ℕ) (room : 2*B^(r+1) ≤ J) :
    MahlerSharp.total (13/10) N < MahlerSharp.total (13/10) T + ((N:ℝ)-T) + 11.49 -
      0.105*J*(r+1) := by
  have g := interval_cap budget first last r
  have fac : J ≤ 2*(J-B^(r+1)) := by omega
  have geo := Nat.mul_le_mul_right (r+1) fac
  have cast : (J:ℝ)*(r+1) ≤ 2*(↑(J-B^(r+1)):ℝ)*(r+1) := by exact_mod_cast geo
  push_cast at g
  linarith only [g,cast]

#print axioms half_interval
#print axioms interval_cap

end Antihydra.MahlerScaleRestart
