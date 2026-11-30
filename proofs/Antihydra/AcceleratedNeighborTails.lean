import proofs.Antihydra.AcceleratedNeighborMiddle

namespace Antihydra.AcceleratedNeighborTails

open Finset AcceleratedReturn AcceleratedNeighbor AcceleratedNeighborDescent AcceleratedNeighborFour
open AcceleratedDouble AcceleratedNeighborOrbit

def orbitDigit (x i : ℕ) := (Z^[i] x)%2

def trace (x n : ℕ) : Word n := fun i => ⟨orbitDigit x i, Nat.mod_lt _ (by decide)⟩

def suffix {d : ℕ} (w : Word (2*d+2)) : Word (d+2) :=
  fun i => w ⟨d+i.val,by have := i.isLt; omega⟩

private theorem trace_bit {x n i : ℕ} (hi : i<n) : bit (trace x n) i=orbitDigit x i := by
  simp [bit,trace,hi]

private theorem suffix_bit {d i : ℕ} (w : Word (2*d+2)) (hi : i<d+2) :
    bit (suffix w) i=bit w (d+i) := by
  simp [bit,suffix,hi,show d+i<2*d+2 by omega]

private theorem chunk_trace {n : ℕ} (x L : ℕ) (hl : L≤n) :
    2^L*(Z^[L] x)=3^L*x+chunk (trace x n) 0 L := by
  induction L with
  | zero => simp [chunk]
  | succ L ih =>
    have rec : 2*(Z^[L+1] x)=3*(Z^[L] x)+orbitDigit x L := by
      rw [Function.iterate_succ_apply']
      change 2*((3*(Z^[L] x)+(Z^[L] x)%2)/2)=3*(Z^[L] x)+(Z^[L] x)%2
      omega
    have old := ih (by omega)
    rw [chunk_succ,Nat.zero_add,trace_bit (by omega),pow_succ,pow_succ]
    calc 2^L*2*(Z^[L+1] x)=2^L*(2*(Z^[L+1] x)) := by ring
         _ = _ := by rw [rec]; nlinarith only [old]

private theorem suffix_value {d : ℕ} (w : Word (2*d+2)) :
    chunk (suffix w) 0 (d+2)=chunk w d (d+2) := by
  unfold chunk
  apply sum_congr rfl
  intro i hi
  rw [Nat.zero_add,suffix_bit w (mem_range.mp hi)]

private theorem midpoint_value {d z : ℕ} (hd : 7≤d) {w : Word (2*d+2)} (h : Candidate w z) :
    2^d*shifted d=3^d*7+chunk w 0 d := by
  have cp : chunk w 0 d=AcceleratedSuffix.recent 0 d := by
    unfold chunk AcceleratedSuffix.recent
    apply sum_congr rfl
    intro i hi
    simp only [Nat.zero_add,AcceleratedFold.weight,half_forced hd h i (mem_range.mp hi)]
  rw [cp]
  simpa only [Nat.zero_add] using AcceleratedSuffix.recent_affine 0 d

/-- If the two-round defect is 3m, the candidate tail has numerator
    equal to the genuine tail from shifted(d)+m, up to one last-bit term. -/
theorem correction {d z x : ℕ} (hd : 7≤d) {w : Word (2*d+2)} (h : Candidate w z)
    (m : ℤ) (hx : (x:ℤ)=(shifted d:ℤ)+m) (he : defect w z=3*m) :
    (2:ℤ)^(d+2)*z+2^(d+1)*(3*m)=3^(d+2)*x+(chunk (suffix w) 0 (d+2):ℤ) := by
  have full := (lift_candidate hd h).1
  have mid := midpoint_value hd h
  have sp := chunk_split w 0 d (d+2)
  simp only [Nat.zero_add,show d+(d+2)=2*d+2 by omega] at sp
  unfold discrepancy at full
  rw [he,sp] at full
  have mid' : (2:ℤ)^d*shifted d=3^d*7+(chunk w 0 d:ℤ) := by exact_mod_cast mid
  have mod : (AcceleratedFold.modulus (d+1):ℤ)=3^(d+1)-2^(d+1) := by
    unfold AcceleratedFold.modulus
    rw [Nat.cast_sub (Nat.pow_le_pow_left (by decide : 2≤3) _)]; push_cast; rfl
  rw [mod] at full
  push_cast at full
  have pw (a : ℤ) : a^(2*d+2)=a^d*a^(d+2) := by rw [←pow_add]; congr 1; omega
  rw [pw,pw] at full
  rw [suffix_value,hx]
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^d≠0)
  simp only [pow_succ] at full ⊢
  linear_combination full - (3^d*3*3)*mid'

/-- The first d+1 bits of the tail are ordinary orbit bits of the
    neighboring midpoint. Its last bit absorbs the parity of m. -/
theorem shadow {d z x : ℕ} (hd : 7≤d) {w : Word (2*d+2)} (h : Candidate w z)
    (m : ℤ) (hx : (x:ℤ)=(shifted d:ℤ)+m) (he : defect w z=3*m) :
    (∀ i<d+1, bit w (d+i)=orbitDigit x i) ∧
    (2:ℤ)*z+3*m+(orbitDigit x (d+1):ℤ)=
       2*(Z^[d+2] x:ℕ)+(bit w (2*d+1):ℤ) := by
  let a := suffix w
  let b := trace x (d+2)
  have cf := correction hd h m hx he
  have trueTrace := chunk_trace (n:=d+2) x (d+2) le_rfl
  have tr : (2:ℤ)^(d+2)*(Z^[d+2] x:ℕ)=3^(d+2)*x+(chunk b 0 (d+2):ℤ) := by
    exact_mod_cast trueTrace
  change _=3^(d+2)*x+(chunk a 0 (d+2):ℤ) at cf
  have low : Nat.ModEq (2^(d+1)) (chunk a 0 (d+2)) (chunk b 0 (d+2)) := by
    apply Nat.modEq_of_dvd
    refine ⟨2*((Z^[d+2] x:ℕ):ℤ)-2*z-3*m,?_⟩
    push_cast
    rw [show (2:ℤ)^(d+2)=2^(d+1)*2 by rw [pow_succ]] at cf tr
    linear_combination cf-tr
  have agrees := first_bits a b 0 (d+1) 1 low
  have same (i : ℕ) (hi : i<d+1) : bit a i=bit b i := by simpa only [Nat.zero_add] using agrees i hi
  have chunkEq : chunk a 0 (d+1)=chunk b 0 (d+1) := by
    unfold chunk
    apply sum_congr rfl
    intro i hi
    rw [Nat.zero_add,same i (mem_range.mp hi)]
  constructor
  · intro i hi
    simpa only [a,b,suffix_bit w (by omega : i<d+2),trace_bit (by omega : i<d+2)] using same i hi
  · rw [chunk_succ,chunkEq] at cf
    rw [chunk_succ] at tr
    push_cast at cf tr
    simp only [Nat.zero_add,a,b,suffix_bit w (by omega : d+1<d+2),
      trace_bit (by omega : d+1<d+2),show d+(d+1)=2*d+1 by omega] at cf tr
    rw [show (2:ℤ)^(d+2)=2^(d+1)*2 by rw [pow_succ]] at cf tr
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^(d+1)≠0)
    linear_combination cf-tr

#print axioms correction
#print axioms shadow

end Antihydra.AcceleratedNeighborTails
