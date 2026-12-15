import proofs.Antihydra.Proof
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Antihydra.HaltingMass

noncomputable def root : ℝ := (Real.sqrt 5-1)/2

private theorem root_bounds : 0<root ∧ root≤4/5 := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have h := Real.sqrt_nonneg (5:ℝ)
  unfold root
  constructor <;> nlinarith

private theorem root_equation : 1+root^3=2*root := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have h : root^2=1-root := by unfold root; nlinarith
  nlinarith [congrArg (fun z:ℝ => root*z) h]

/-- First-passage mass by depth n for fair future parity bits and r open
    tree slots. Zero open slots means a finite first passage already occurred. -/
def hit : ℕ→ℕ→ℚ
  | 0,r => if r=0 then 1 else 0
  | _+1,0 => 1
  | n+1,r+1 => (hit n r+hit n (r+3))/2

/-- Explicit all-depth bound and convergence rate for fair residue lifts. -/
theorem fair_approximation (d r : ℕ) :
    0≤root^r-(hit d r:ℝ) ∧
    root^r-(hit d r:ℝ)≤(4/5:ℝ)^r*(189/200:ℝ)^d := by
  induction d generalizing r with
  | zero =>
    cases r with
    | zero => norm_num [hit]
    | succ r =>
      simp only [hit,Nat.succ_ne_zero,if_false,Rat.cast_zero,sub_zero,pow_zero,mul_one]
      exact ⟨pow_nonneg root_bounds.1.le _,pow_le_pow_left₀ root_bounds.1.le root_bounds.2 _⟩
  | succ d ih =>
    cases r with
    | zero =>
      simp only [hit,pow_zero,Rat.cast_one,sub_self,le_refl,one_mul,true_and]
      positivity
    | succ r =>
      have exact_root : root^(r+1)=(root^r+root^(r+3))/2 := by
        rw [pow_add,pow_add,pow_one]
        nlinarith only [congrArg (fun z:ℝ => root^r*z) root_equation]
      have contract : (((4/5:ℝ)^r*(189/200:ℝ)^d)+((4/5:ℝ)^(r+3)*(189/200:ℝ)^d))/2 =
          (4/5:ℝ)^(r+1)*(189/200:ℝ)^(d+1) := by
        rw [pow_add,pow_add,pow_succ]; ring
      have a := ih r
      have b := ih (r+3)
      rw [exact_root,hit]
      push_cast
      constructor <;> linarith only [a.1,a.2,b.1,b.2,contract]

def Halts (h : ℕ) := ∃ t, credit t h<0

private noncomputable def weight (r : ℕ) : ℝ := (2/3:ℝ)*(1/3:ℝ)^r

noncomputable def contribution (r : ℕ) : ℝ := by
  classical
  exact if Halts (8+r) then weight r else 0

noncomputable def ordinary : ℝ := ∑' r, contribution r

private theorem allowed (r : ℕ) : 0≤contribution r ∧ contribution r≤weight r := by
  classical
  have h : 0≤weight r := by unfold weight; positivity
  unfold contribution
  split <;> simp_all

private theorem sum_weight : Summable weight :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num)).mul_left _

private theorem sum_contribution : Summable contribution :=
  Summable.of_nonneg_of_le (fun n => (allowed n).1) (fun n => (allowed n).2) sum_weight

private theorem tail_weight : (∑' r : ℕ, weight (r+1))=1/3 := by
  unfold weight
  simp_rw [pow_succ,←mul_assoc]
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The full atom at ordinary offset zero separates the two possible outcomes
    with a fixed gap. This equivalence does not require a known stopping time. -/
theorem isolate_seed : (1/3:ℝ)<ordinary ↔ Halts 8 := by
  classical
  have tail := Summable.tsum_le_tsum (fun n => (allowed (n+1)).2)
    ((summable_nat_add_iff 1).2 sum_contribution) ((summable_nat_add_iff 1).2 sum_weight)
  rw [tail_weight] at tail
  have pos : 0≤∑' n : ℕ, contribution (n+1) := tsum_nonneg (fun n => (allowed _).1)
  rw [ordinary,sum_contribution.tsum_eq_zero_add]
  by_cases h : Halts 8
  · simp only [contribution,Nat.add_zero,if_pos h,weight,pow_zero,mul_one] at *
    exact ⟨fun _ => h,fun _ => by linarith⟩
  · have v : contribution 0=0 := by simp [contribution,h]
    rw [v,zero_add]
    exact ⟨fun greater => (not_lt_of_ge tail greater).elim,fun yes => (h yes).elim⟩

theorem offset_two : Halts 10 := ⟨7,by decide⟩

private theorem odd_offset (n : ℕ) : Halts (8+(2*n+1)) := by
  refine ⟨1,?_⟩
  simp [credit,height,show (8+(2*n+1))%2=1 by omega]

private theorem odd_total : (∑' n : ℕ, contribution (2*n+1))=1/4 := by
  classical
  have term (n : ℕ) : contribution (2*n+1)=(2/9:ℝ)*(1/9:ℝ)^n := by
    simp only [contribution,if_pos (odd_offset n),weight,pow_succ,pow_mul]
    norm_num
    ring
  simp_rw [term]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Immediate halters at odd offsets and the known seven-round halter at
    offset two give a rigorous gap between the two possible ranges. -/
theorem separated_ranges :
    (Halts 8 → 107/108≤ordinary) ∧ (¬Halts 8 → 35/108≤ordinary ∧ ordinary≤1/3) := by
  classical
  have ev : Summable (fun k : ℕ => contribution (2*k)) :=
    sum_contribution.comp_injective (show Function.Injective (fun k : ℕ => 2*k) from fun x y h => by dsimp at h; omega)
  have od : Summable (fun k : ℕ => contribution (2*k+1)) :=
    sum_contribution.comp_injective (show Function.Injective (fun k : ℕ => 2*k+1) from fun x y h => by dsimp at h; omega)
  have rest := (summable_nat_add_iff 1).2 ev
  have lower := rest.le_tsum 0 (fun j _ => (allowed _).1)
  have ex : contribution 2=2/27 := by norm_num [contribution,weight,offset_two]
  change contribution 2≤∑' n : ℕ, contribution (2*(n+1)) at lower
  rw [ex] at lower
  have split := tsum_even_add_odd ev od
  rw [odd_total,ev.tsum_eq_zero_add] at split
  change contribution 0+(∑' n : ℕ, contribution (2*(n+1)))+1/4=ordinary at split
  constructor
  · intro h
    have c : contribution 0=2/3 := by simp [contribution,h,weight]
    linarith
  · intro h
    have c : contribution 0=0 := by simp [contribution,h]
    exact ⟨by linarith,le_of_not_gt (fun v => h (isolate_seed.mp v))⟩

#print axioms separated_ranges
#print axioms fair_approximation
#print axioms isolate_seed
#print axioms offset_two

end Antihydra.HaltingMass
