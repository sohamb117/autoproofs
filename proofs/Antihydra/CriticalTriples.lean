import proofs.Antihydra.MahlerLagCounts
import proofs.Antihydra.MahlerNextEven

namespace Antihydra.CriticalTriples

open Finset MahlerOrbit MahlerQuarter
open private height_floor from proofs.Antihydra.Proof

/-- Read the true length-N seed prefix cyclically. -/
def digit (N i : ℕ) : ℕ := evenBit (i%N)

def weight (N a i : ℕ) : ℕ := digit N i + digit N (i+a) + digit N (i+2*a)

/-- Counts all-odd arithmetic triples in the true cyclic prefix. -/
def holes (N a : ℕ) : ℕ := ∑ i ∈ range N, (1-weight N a i)

/-- Each weight-two triple contributes one and each weight-three triple two. -/
def excess (N a : ℕ) : ℕ := ∑ i ∈ range N, (weight N a i-1)

def mismatch (N a i : ℕ) : ℕ := if digit N i=digit N (i+3*a) then 0 else 1

def totalMismatch (N a : ℕ) : ℕ := ∑ i ∈ range N, mismatch N a i

private theorem shift_sum (f : ℕ → ℕ) (N a : ℕ) (period : ∀ j, f (N+j)=f j) :
    (∑ i ∈ range N, f (i+a))=∑ i ∈ range N, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    let g (i : ℕ) := f (i+a)
    have h := (sum_range_succ' g N).symm.trans (sum_range_succ g N)
    change (∑ i ∈ range N, f (i+1+a)) + f (0+a) = (∑ i ∈ range N, f (i+a)) + f (N+a) at h
    simp only [Nat.zero_add,period] at h
    rw [show (fun i => f (i+(a+1)))=(fun i => f (i+1+a)) by funext i; congr 1; omega]
    omega

private theorem digit_period (N j : ℕ) : digit N (N+j)=digit N j := by
  simp [digit,Nat.add_mod_left]

private theorem weight_period (N a j : ℕ) : weight N a (N+j)=weight N a j := by
  simp only [weight, Nat.add_assoc, digit_period]

private theorem seed_sum (N : ℕ) : (∑ i ∈ range N, evenBit i)=evens N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sum_range_succ,ih,evens_step]

private theorem digit_sum (N : ℕ) : (∑ i ∈ range N, digit N i)=evens N := by
  rw [←seed_sum N]
  apply sum_congr rfl
  intro i hi
  simp [digit,Nat.mod_eq_of_lt (mem_range.mp hi)]

private theorem weight_sum (N a : ℕ) : (∑ i ∈ range N, weight N a i)=3*evens N := by
  simp only [weight,sum_add_distrib,shift_sum (digit N) N _ (digit_period N),digit_sum]
  omega

/-- The total imbalance equals the credit, exactly for every stride. -/
theorem balance (N a : ℕ) : 3*evens N + holes N a = N + excess N a := by
  have absid (i : ℕ) : weight N a i+(1-weight N a i)=1+(weight N a i-1) := by omega
  have sum : (∑ i ∈ range N, (weight N a i + (1-weight N a i))) =
      ∑ i ∈ range N, (1+(weight N a i-1)) := sum_congr rfl (fun i _ => absid i)
  simpa only [sum_add_distrib,weight_sum,sum_const,card_range,nsmul_eq_mul,mul_one,holes,excess] using sum

private theorem point (N a i : ℕ) : mismatch N a i ≤
    (1-weight N a i)+(weight N a i-1)+((1-weight N a (i+a))+(weight N a (i+a)-1)) := by
  unfold mismatch
  split
  · omega
  · rename_i diff
    have rel : weight N a (i+a)+digit N i = weight N a i+digit N (i+3*a) := by
      simp only [weight, show i+a+a=i+2*a by omega, show i+a+2*a=i+3*a by omega]
      omega
    omega

theorem variation (N a : ℕ) : totalMismatch N a≤2*(holes N a+excess N a) := by
  let g (i : ℕ) := (1-weight N a i)+(weight N a i-1)
  have shift := shift_sum g N a (fun j => by simp only [g,weight_period])
  have inequality := sum_le_sum (s:=range N) (fun i _ => point N a i)
  change totalMismatch N a ≤ ∑ i ∈ range N, (g i+g (i+a)) at inequality
  rw [sum_add_distrib,shift] at inequality
  simp only [g,sum_add_distrib] at inequality
  unfold holes excess
  omega

private theorem ordinary_mismatch {N a n : ℕ} (len : n+3*a≤N) :
    lagCount false (3*a) n≤totalMismatch N a := by
  have formula : lagCount false (3*a) n=∑ i ∈ range n, mismatch N a i := by
    rw [lagCount,card_filter]
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    simp only [matchAt,mismatch,digit,Nat.mod_eq_of_lt (show i<N by omega),
      Nat.mod_eq_of_lt (show i+3*a<N by omega),decide_eq_false_iff_not,evenBit,p]
    split <;> split <;> omega
  rw [formula]
  exact sum_le_sum_of_subset (range_mono (by omega))

/-- A genuine ordinary lag bound gives simultaneous lower bounds for both
signs of the cyclic triple defect at any credit-minus-one prefix. -/
theorem critical {N a n : ℕ} (bank : credit N 8= -1) (len : n+3*a≤N) :
    lagCount false (3*a) n+2≤4*holes N a ∧ lagCount false (3*a) n≤4*excess N a+2 := by
  have bal := balance N a
  have d := (ordinary_mismatch len).trans (variation N a)
  rw [credit_eq_evens] at bank
  omega

/-- Fully kernel-checked logarithmic growth, uniformly in the stride.
The published quantitative lag theorem further strengthens the lag-count
input to order log(N) loglog(N) on its stated range. -/
theorem critical_growth {N a s k : ℕ} (bank : credit N 8= -1) (stride : 0<a)
    (large : 6*a+10≤s) (size : s*2^k+3*a≤N) :
    lagCount false (3*a) s+k+2≤4*holes N a ∧ lagCount false (3*a) s+k≤4*excess N a+2 := by
  have lower := lag_count_growth (h:=3*a) (s:=s) (N:=s*2^k) (k:=k) (by omega) (by omega) le_rfl false
  have crit := critical bank size
  omega

/-- The ordinary triple starting at i, with no wraparound. -/
def localWeight (i : ℕ) := evenBit i+evenBit (i+1)+evenBit (i+2)

def heavy (m : ℕ) := ∑ i ∈ range m, (localWeight i-1)

def divisible (m : ℕ) := ((range m).filter fun i => 8∣height i 8-1).card

private theorem triple_arithmetic (i : ℕ) : localWeight i=0 ↔ 8∣height i 8-1 := by
  have hv := MahlerNextEven.next_hit i
  have gap_test : localWeight i=0 ↔ 3≤MahlerNextEven.gap i := by
    constructor
    · intro z
      by_contra! small
      have cases : MahlerNextEven.gap i=0 ∨ MahlerNextEven.gap i=1 ∨ MahlerNextEven.gap i=2 := by omega
      rcases cases with h|h|h <;> simp only [MahlerNextEven.nextEven,h,Nat.add_zero] at hv <;>
        unfold localWeight at z <;> omega
    · intro le
      have a := MahlerNextEven.before_next (t:=i) (j:=0) (by omega)
      have b := MahlerNextEven.before_next (t:=i) (j:=1) (by omega)
      have c := MahlerNextEven.before_next (t:=i) (j:=2) (by omega)
      have a0 : evenBit i=0 := by simpa only [Nat.add_zero] using a
      simp [localWeight,a0,b,c]
  have pos := (height_floor i).1
  exact gap_test.trans (show 2^3∣height i 8-1 ↔ 3≤padicValNat 2 (height i 8-1) from
    padicValNat_dvd_iff_le (p:=2) (by omega)).symm

private theorem local_hole_sum (m : ℕ) : (∑ i ∈ range m, (1-localWeight i))=divisible m := by
  rw [divisible,card_filter]
  apply sum_congr rfl
  intro i _
  by_cases z : localWeight i=0
  · simp [z,(triple_arithmetic i).1 z]
  · have nd := mt (triple_arithmetic i).2 z
    simp only [if_neg nd]
    omega

private theorem interior {i n : ℕ} (lt : i<n+1) : weight (n+3) 1 i=localWeight i := by
  simp only [weight,localWeight,digit,show 2*1=2 by decide,
    Nat.mod_eq_of_lt (show i<n+3 by omega),Nat.mod_eq_of_lt (show i+1<n+3 by omega),
    Nat.mod_eq_of_lt (show i+2<n+3 by omega)]

private theorem edge_weights (n : ℕ) :
    weight (n+3) 1 (n+1)=evenBit (n+1)+evenBit (n+2)+1 ∧
    weight (n+3) 1 (n+2)=evenBit (n+2)+2 := by
  have z : digit (n+3) (n+3)=1 := by simp [digit,evenBit,p,height]
  have one : digit (n+3) (n+4)=1 := by
    rw [show n+4=n+3+1 by omega,digit_period]
    simp only [digit,Nat.mod_eq_of_lt (show 1<n+3 by omega)]
    decide
  have D (j : ℕ) (lt : j<n+3) : digit (n+3) j=evenBit j :=
    congrArg evenBit (Nat.mod_eq_of_lt lt)
  simp only [weight,show 2*1=2 by decide,show n+1+1=n+2 by omega,show n+1+2=n+3 by omega,
    show n+2+1=n+3 by omega,show n+2+2=n+4 by omega,z,one,D _ (show n+1<n+3 by omega),
    D _ (show n+2<n+3 by omega)]
  trivial

/-- Since the true first digit is one, no cyclic triple crossing the
origin can be an all-odd triple. -/
theorem holes_eq_divisible (n : ℕ) : holes (n+3) 1=divisible (n+1) := by
  rw [holes,show n+3=n+1+1+1 by omega,sum_range_succ,sum_range_succ]
  simp only [show n+1+1+1=n+3 by omega,show n+1+1=n+2 by omega]
  have edge := edge_weights n
  have eq : (∑ i ∈ range (n+1), (1-weight (n+3) 1 i))=divisible (n+1) := by
    rw [←local_hole_sum]
    exact sum_congr rfl (fun i hi => by rw [interior (mem_range.mp hi)])
  omega

private theorem terminal {n : ℕ} (prior : 0≤credit n 8) (bank : credit (n+3) 8= -1) :
    evenBit (n+1)=0 ∧ evenBit (n+2)=0 := by
  rw [credit_eq_evens] at prior bank
  have e := evens_step n
  have f := evens_step (n+1)
  have g := evens_step (n+2)
  rw [show n+1+1=n+2 by omega] at f
  rw [show n+2+1=n+3 by omega] at g
  omega

theorem excess_eq_heavy {n : ℕ} (prior : 0≤credit n 8) (bank : credit (n+3) 8= -1) :
    excess (n+3) 1=heavy (n+1)+1 := by
  rw [excess,show n+3=n+1+1+1 by omega,sum_range_succ,sum_range_succ]
  simp only [show n+1+1+1=n+3 by omega,show n+1+1=n+2 by omega]
  have edge := edge_weights n
  have last := terminal prior bank
  have eq : (∑ i ∈ range (n+1), (weight (n+3) 1 i-1))=heavy (n+1) :=
    sum_congr rfl (fun i hi => by rw [interior (mem_range.mp hi)])
  omega

/-- Local weight-two triples have height residue 2, 3 or 4 modulo 8.
Residue zero supplies three even heights. -/
def residueExcess (h : ℕ) : ℕ :=
  if h%8=0 then 2 else if h%8=2 ∨ h%8=3 ∨ h%8=4 then 1 else 0

theorem heavy_residues (m : ℕ) : heavy m=∑ i ∈ range m, residueExcess (height i 8) := by
  apply sum_congr rfl
  intro i _
  let h := height i 8
  change ((1-h%2)+(1-(3*h/2)%2)+(1-(3*(3*h/2)/2)%2))-1=residueExcess h
  unfold residueExcess
  have mod8 := Nat.mod_lt h (by decide : 0<8)
  interval_cases r : h%8 <;> simp [r] <;> omega

/-- At first failure ordinary windows have exactly two more zero triples
than weighted heavy triples; all other global counts are unwrapped. -/
theorem exact_residue_balance {n : ℕ} (prior : 0≤credit n 8) (bank : credit (n+3) 8= -1) :
    divisible (n+1)=(∑ i ∈ range (n+1), residueExcess (height i 8))+2 := by
  have eq := balance (n+3) 1
  rw [holes_eq_divisible,excess_eq_heavy prior bank,heavy_residues] at eq
  rw [credit_eq_evens] at bank
  omega

/-- An unconditional true-seed inequality at every prefix of length at
least three. Each deficit from the one-third threshold is charged to
actual shifted heights divisible by eight, with an additional lag bonus. -/
theorem seed_bound (n : ℕ) :
    2*(n+3)+lagCount false 3 n ≤ 6*evens (n+3)+4*divisible (n+1) := by
  have bal := balance (n+3) 1
  have d := (ordinary_mismatch (a:=1) (n:=n) (N:=n+3) (by omega)).trans (variation (n+3) 1)
  rw [holes_eq_divisible] at bal d
  norm_num only [Nat.mul_one] at d
  omega

/-- Both classes must occur genuinely inside a first-failure word.
The ordinary excess counts a 3-even triple twice. -/
theorem first_failure_patterns {n s k : ℕ} (prior : 0≤credit n 8) (bank : credit (n+3) 8= -1)
    (large : 16≤s) (size : s*2^k≤n) :
    lagCount false 3 s+k+2 ≤ 4*divisible (n+1) ∧
    lagCount false 3 s+k ≤ 4*heavy (n+1)+6 := by
  have b := critical_growth (N:=n+3) (a:=1) bank (by decide) (by omega : 6*1+10≤s) (by omega : s*2^k+3*1≤n+3)
  rw [holes_eq_divisible,excess_eq_heavy prior bank] at b
  norm_num only [Nat.mul_one] at b
  omega

#print axioms heavy_residues
#print axioms exact_residue_balance
#print axioms holes_eq_divisible
#print axioms seed_bound
#print axioms first_failure_patterns
#print axioms balance
#print axioms variation
#print axioms critical
#print axioms critical_growth

end Antihydra.CriticalTriples
