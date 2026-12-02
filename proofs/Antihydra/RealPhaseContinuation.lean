import proofs.Antihydra.RealPhaseCover
import proofs.Antihydra.MahlerQuarter

namespace Antihydra.RealPhaseContinuation

open Finset Filter
open scoped Topology

/-- A single coherent sequence of blocks. The output phase of each block
is the input phase of its successor. -/
structure Orbit (x : ℝ) where
  phase : ℕ → Set.Icc (0:ℝ) 1
  word : ℕ → ℕ
  start : (phase 0 : ℝ)=x
  bounded (k : ℕ) : word k<65536
  sparse (k : ℕ) : (RealPhaseCover.block 16 (word k)).2≤5
  next_phase (k : ℕ) : 43046721*(phase k : ℝ)=
    ((RealPhaseCover.block 16 (word k)).1:ℝ)+65536*(phase (k+1) : ℝ)

/-- Iterating the certified cover with one choice function gives a coherent
orbit for every real starting phase in the closed unit interval. -/
theorem exists_orbit (x : ℝ) (lo : 0≤x) (hi : x≤1) : Nonempty (Orbit x) := by
  classical
  let Phase := Set.Icc (0:ℝ) 1
  have step (t : Phase) : ∃ wy : ℕ × Phase,
      wy.1<65536 ∧ (RealPhaseCover.block 16 wy.1).2≤5 ∧
      43046721*(t:ℝ)=((RealPhaseCover.block 16 wy.1).1:ℝ)+65536*(wy.2:ℝ) := by
    obtain ⟨w,small,sparse,y,lower,upper,eq⟩ := RealPhaseCover.cover t t.2.1 t.2.2
    exact ⟨(w,⟨y,lower,upper⟩),small,sparse,eq⟩
  let pick (t : Phase) := Classical.choose (step t)
  let states : ℕ → Phase := Nat.rec ⟨x,lo,hi⟩ (fun _ t => (pick t).2)
  exact ⟨{
    phase := states
    word := fun k => (pick (states k)).1
    start := rfl
    bounded := fun k => (Classical.choose_spec (step (states k))).1
    sparse := fun k => (Classical.choose_spec (step (states k))).2.1
    next_phase := fun k => (Classical.choose_spec (step (states k))).2.2 }⟩

/-- Contraction of the tail after one sixteen-digit block. -/
noncomputable def ratio : ℝ := 65536/43046721

noncomputable def partialValue {x : ℝ} (o : Orbit x) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, ratio^k * (((RealPhaseCover.block 16 (o.word k)).1:ℝ)/43046721)

theorem expansion {x : ℝ} (o : Orbit x) (n : ℕ) :
    x=partialValue o n+ratio^n*(o.phase n:ℝ) := by
  induction n with
  | zero => simp [partialValue,o.start]
  | succ n ih =>
    have step : (o.phase n:ℝ)=((RealPhaseCover.block 16 (o.word n)).1:ℝ)/43046721+
        ratio*(o.phase (n+1):ℝ) := by
      unfold ratio
      linarith [o.next_phase n]
    calc x=partialValue o n+ratio^n*(o.phase n:ℝ) := ih
         _=partialValue o (n+1)+ratio^(n+1)*(o.phase (n+1):ℝ) := by
           rw [step]
           simp only [partialValue,sum_range_succ,pow_succ]
           ring

theorem remainder_zero {x : ℝ} (o : Orbit x) :
    Tendsto (fun n => ratio^n*(o.phase n:ℝ)) atTop (𝓝 0) := by
  have pos : 0≤ratio := by norm_num [ratio]
  have small : ratio<1 := by norm_num [ratio]
  apply squeeze_zero (fun n => mul_nonneg (pow_nonneg pos _) (o.phase n).2.1)
    (fun n => mul_le_of_le_one_right (pow_nonneg pos _) (o.phase n).2.2)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one pos small

/-- The infinite sparse continuation represents the original phase exactly. -/
theorem values_converge {x : ℝ} (o : Orbit x) : Tendsto (partialValue o) atTop (𝓝 x) := by
  have eq (n : ℕ) : partialValue o n=x-ratio^n*(o.phase n:ℝ) := by linarith [expansion o n]
  simpa only [funext eq,sub_zero] using (tendsto_const_nhds (x:=x)).sub (remainder_zero o)

/-- Read the low bits of w in chronological order, reconstructing the
initial real phase backwards from the specified terminal phase. -/
noncomputable def readWord : ℕ → ℕ → ℝ → ℝ
  | 0, _, y => y
  | n+1, w, y => (2/3)*((w%2:ℕ)+readWord n (w/2) y)

theorem read_numerator (n w : ℕ) (y : ℝ) :
    (3:ℝ)^n*readWord n w y=((RealPhaseCover.block n w).1:ℝ)+2^n*y := by
  induction n generalizing w with
  | zero => simp [readWord,RealPhaseCover.block]
  | succ n ih =>
    simp only [readWord,RealPhaseCover.block,pow_succ,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow]
    linear_combination 2*ih (w/2)

private theorem bounded_read (n w : ℕ) {y : ℝ} (lo : 0≤y) (hi : y≤2) :
    0≤readWord n w y ∧ readWord n w y≤2 := by
  induction n generalizing w with
  | zero => exact ⟨lo,hi⟩
  | succ n ih =>
    have old := ih (w/2)
    have top : ((w%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show w%2≤1 by omega)
    constructor
    · exact mul_nonneg (by norm_num) (add_nonneg (by positivity) old.1)
    · simp only [readWord]
      linarith [old.2]

/-- At each digit boundary j in block k, reconstruct the remaining suffix
from the next block's genuine chosen phase. -/
noncomputable def inside {x : ℝ} (o : Orbit x) (k j : ℕ) : ℝ :=
  readWord (16-j) (o.word k/2^j) (o.phase (k+1))

def digit {x : ℝ} (o : Orbit x) (k j : ℕ) : ℕ := (o.word k/2^j)%2

theorem inside_bounds {x : ℝ} (o : Orbit x) (k j : ℕ) :
    0 ≤ inside o k j ∧ inside o k j≤2 :=
  bounded_read _ _ (o.phase (k+1)).2.1 ((o.phase (k+1)).2.2.trans (by norm_num))

theorem inside_start {x : ℝ} (o : Orbit x) (k : ℕ) :
    inside o k 0=(o.phase k:ℝ) := by
  simp only [inside,Nat.sub_zero,pow_zero,Nat.div_one]
  have eq := read_numerator 16 (o.word k) (o.phase (k+1))
  norm_num1 at eq
  linarith [o.next_phase k]

theorem inside_end {x : ℝ} (o : Orbit x) (k : ℕ) :
    inside o k 16=(o.phase (k+1):ℝ) := rfl

/-- All individual digit transitions obey the beta recurrence, including
the last digit transitioning to the phase of the next block. -/
theorem digit_step {x : ℝ} (o : Orbit x) (k j : ℕ) (lt : j<16) :
    3*inside o k j=2*(digit o k j:ℝ)+2*inside o k (j+1) := by
  have rem : 16-j=(16-(j+1))+1 := by omega
  unfold inside digit
  rw [rem,readWord,pow_succ,Nat.div_div_eq_div_mul]
  ring

private theorem word_count (n w : ℕ) :
    ∑ j ∈ range n,(w/2^j)%2=(RealPhaseCover.block n w).2 := by
  induction n generalizing w with
  | zero => simp [RealPhaseCover.block]
  | succ n ih =>
    have shift (j : ℕ) : w/2^(j+1)=w/2/2^j := by
      rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]
    rw [sum_range_succ',RealPhaseCover.block]
    simp_rw [shift]
    simp [ih,Nat.add_comm]

theorem digits_count {x : ℝ} (o : Orbit x) (k : ℕ) :
    ∑ j ∈ range 16,digit o k j=(RealPhaseCover.block 16 (o.word k)).2 :=
  word_count _ _

/-- Number of ones in the first n complete blocks. -/
def ones {x : ℝ} (o : Orbit x) (n : ℕ) : ℕ :=
  ∑ k ∈ range n,(RealPhaseCover.block 16 (o.word k)).2

theorem ones_bound {x : ℝ} (o : Orbit x) (n : ℕ) : ones o n≤5*n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have sparse := o.sparse n
    change (∑ k ∈ range n, (RealPhaseCover.block 16 (o.word k)).2)≤5*n at ih
    rw [ones,sum_range_succ]
    omega

/-- Every complete block spends at least one unit of credit. Any finite
initial bank becomes and stays negative along the block endpoints. -/
theorem eventual_negative {x : ℝ} (o : Orbit x) (bank : ℤ) :
    ∃ K : ℕ, ∀ n≥K, bank+3*(ones o n:ℤ)-16*n<0 := by
  refine ⟨bank.natAbs+1,?_⟩
  intro n late
  have count := ones_bound o n
  have abs : bank ≤ (bank.natAbs : ℤ) := Int.le_natAbs
  omega

/-- State after reading k consecutive ones in the normalization where an
even digit acts by x ↦ 3x/2−1. The full representable interval is [0,2]. -/
noncomputable def afterOnes (x : ℝ) (k : ℕ) : ℝ :=
  2-(3/2:ℝ)^k*(2-x)

theorem afterOnes_step (x : ℝ) (k : ℕ) :
    afterOnes x (k+1)=(3/2:ℝ)*afterOnes x k-1 := by
  simp only [afterOnes,pow_succ]
  ring

/-- Discounting the all-one prefix reconstructs the original real value. -/
theorem prefix_value (x : ℝ) (k : ℕ) :
    x=2*(1-(2/3:ℝ)^k)+(2/3:ℝ)^k*afterOnes x k := by
  have inv : (2/3:ℝ)^k*(3/2:ℝ)^k=1 := by rw [←mul_pow]; norm_num
  unfold afterOnes
  linear_combination (2-x)*inv

theorem full_values_converge (x : ℝ) (k : ℕ) (o : Orbit (afterOnes x k)) :
    Tendsto (fun n => 2*(1-(2/3:ℝ)^k)+(2/3:ℝ)^k*partialValue o n) atTop (𝓝 x) := by
  have lim := (tendsto_const_nhds (x:=2*(1-(2/3:ℝ)^k))).add
    ((tendsto_const_nhds (x:=(2/3:ℝ)^k)).mul (values_converge o))
  simpa only [← prefix_value x k] using lim

/-- Starting anywhere in [0,2), finitely many legal ones reach [0,1].
For x=2 every all-one step stays at 2, so the strict endpoint matters. -/
theorem normalization (x : ℝ) (lo : 0≤x) (hi : x<2) :
    ∃ k : ℕ, 0≤afterOnes x k ∧ afterOnes x k≤1 ∧
      ∀ j<k, 1<afterOnes x j ∧ afterOnes x j<2 := by
  classical
  have gap : 0<2-x := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(2-x)) (by norm_num : (1:ℝ)<3/2)
  have enough : 1<(3/2:ℝ)^n*(2-x) := (div_lt_iff₀ gap).mp hn
  let ex : ∃ n : ℕ, afterOnes x n≤1 := ⟨n,by unfold afterOnes; linarith⟩
  let k := Nat.find ex
  have first (j : ℕ) (lt : j<k) : 1<afterOnes x j := lt_of_not_ge (Nat.find_min ex lt)
  refine ⟨k,?_,Nat.find_spec ex,?_⟩
  · cases h : k with
    | zero => simpa [afterOnes] using lo
    | succ j =>
      have prior := first j (by omega)
      rw [afterOnes_step]
      linarith
  · intro j lt
    exact ⟨first j lt,sub_lt_self _ (mul_pos (by positivity) gap)⟩

/-- The exact real phase of the genuine seed eight at every ordinary time
admits a continuation that ultimately spends any initial bank. The chosen
words obey the real recurrence; the actual integer heights choose their own
parities. A finite all-one prefix contributes two credits per round. -/
theorem genuine_phase_alternative (t : ℕ) (bank : ℤ) :
    ∃ k : ℕ, ∃ o : Orbit (afterOnes (2*MahlerOrbit.f t) k),
      Tendsto (partialValue o) atTop (𝓝 (afterOnes (2*MahlerOrbit.f t) k)) ∧
      ∃ K : ℕ, ∀ n≥K, bank+2*k+3*(ones o n:ℤ)-16*n<0 := by
  obtain ⟨flo,fhi⟩ := MahlerQuarter.f_bounds t
  obtain ⟨k,lo,hi,_⟩ := normalization (2*MahlerOrbit.f t) (by linarith) (by linarith)
  obtain ⟨o⟩ := exists_orbit _ lo hi
  exact ⟨k,o,values_converge o,eventual_negative o (bank+2*k)⟩

/-- Value of the first t genuine parity digits, in x=2f normalization. -/
noncomputable def genuinePrefix (t : ℕ) : ℝ :=
  ∑ j ∈ range t,(2/3:ℝ)^j*(2/3)*(MahlerQuarter.evenBit j:ℝ)

open private bit_real from proofs.Antihydra.MahlerQuarter

theorem genuine_split (t : ℕ) :
    2*MahlerOrbit.f 0=genuinePrefix t+(2/3:ℝ)^t*(2*MahlerOrbit.f t) := by
  induction t with
  | zero => simp [genuinePrefix]
  | succ t ih =>
    have split : 2*MahlerOrbit.f t=(2/3:ℝ)*(MahlerQuarter.evenBit t:ℝ)+
        (2/3:ℝ)*(2*MahlerOrbit.f (t+1)) := by linarith [bit_real t]
    calc 2*MahlerOrbit.f 0=genuinePrefix t+(2/3:ℝ)^t*(2*MahlerOrbit.f t) := ih
         _=genuinePrefix (t+1)+(2/3:ℝ)^(t+1)*(2*MahlerOrbit.f (t+1)) := by
           rw [split]
           simp only [genuinePrefix,sum_range_succ,pow_succ]
           ring

/-- Retain every actual digit before t and the real value of the entire
seed-eight expansion. The alternative tail eventually drives the actual
finite bank at t negative along all subsequent block endpoints. -/
theorem genuine_prefix_alternative (t : ℕ) :
    ∃ k : ℕ, ∃ o : Orbit (afterOnes (2*MahlerOrbit.f t) k),
      Tendsto (fun n => genuinePrefix t+(2/3:ℝ)^t*
        (2*(1-(2/3:ℝ)^k)+(2/3:ℝ)^k*partialValue o n)) atTop (𝓝 (2*MahlerOrbit.f 0)) ∧
      ∃ K : ℕ, ∀ n≥K, credit t 8+2*k+3*(ones o n:ℤ)-16*n<0 := by
  obtain ⟨k,o,_,crash⟩ := genuine_phase_alternative t (credit t 8)
  refine ⟨k,o,?_,crash⟩
  have lim := (tendsto_const_nhds (x:=genuinePrefix t)).add
    ((tendsto_const_nhds (x:=(2/3:ℝ)^t)).mul (full_values_converge (2*MahlerOrbit.f t) k o))
  simpa only [← genuine_split t] using lim

#print axioms genuine_prefix_alternative
#print axioms inside_start
#print axioms digit_step
#print axioms digits_count
#print axioms full_values_converge
#print axioms exists_orbit
#print axioms expansion
#print axioms values_converge
#print axioms eventual_negative
#print axioms normalization
#print axioms genuine_phase_alternative

end Antihydra.RealPhaseContinuation
