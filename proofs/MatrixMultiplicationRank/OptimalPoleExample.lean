import proofs.MatrixMultiplicationRank.BalancedCycleExample

/-! An exact upper and lower valuation certificate for the 23-product example.
Integer arrow numerators absorb twice the rational term weight into A. -/
namespace MatrixRank.OptimalPoleExample

open MatrixProductIsotopy.Corpus
open MatrixRank.BalancedCycleExample (terms)

abbrev Arr := Array ℤ

def mul (p q : Arr) : Arr := Array.ofFn fun k : Fin 9 =>
  let i := k.val / 3
  let j := k.val % 3
  p[3*i]! * q[j]! + p[3*i+1]! * q[j+3]! + p[3*i+2]! * q[j+6]!

def numerator (t : Term) (a : Fin 3) : Arr :=
  if a = 0 then t.a.map (t.twiceWeight * ·) else if a = 1 then t.b else t.c

def trace (m : Arr) : ℤ := m[0]! + m[4]! + m[8]!

def mixed (i j k : Fin 23) : Arr :=
  mul (mul (numerator terms[i.val]! 0) (numerator terms[j.val]! 1)) (numerator terms[k.val]! 2)

def fiveWord : Arr :=
  mul (mul (mul (mul (mixed 2 2 17) (mixed 17 17 2)) (mixed 17 17 22)) (mixed 7 7 17))
    (mixed 22 22 7)

set_option maxRecDepth 100000 in
theorem trace_numerator : trace fiveWord = -18 := by decide +kernel

theorem five_trace : (trace fiveWord : ℚ) / 2^5 = -9/16 := by rw [trace_numerator]; norm_num

def basis : Array Arr := #[#[0, 1, 0, 1, 0, 0, 0, 0, 1], #[0, 1, 0, 0, 0, 1, 1, 0, 0], #[1, 1, 0, 1, 0, 0, 0, 0, 1]]
def inverseBasis : Array Arr := #[#[0, 1, 0, 1, 0, 0, 0, 0, 1], #[0, 0, 1, 1, 0, 0, 0, 1, 0], #[0, 1, 0, 1, -1, 0, 0, 0, 1]]
def weights : Array Arr := #[#[3, 1, 0], #[2, 1, 0], #[1, 0, 0]]
def lower : Array Arr := #[
  #[5, -1, 0],
  #[6, 0, -3],
  #[1, 1, -1],
  #[3, 1, -1],
  #[3, 1, 0],
  #[7, 0, -3],
  #[3, 0, -1],
  #[4, 0, -3],
  #[4, 1, -1],
  #[5, -1, 0],
  #[4, 0, 0],
  #[8, -1, -2],
  #[1, 1, -1],
  #[6, 0, -3],
  #[3, 0, 0],
  #[5, 1, -1],
  #[4, 0, -3],
  #[1, 0, 0],
  #[4, 0, -3],
  #[1, 1, -1],
  #[4, 1, -3],
  #[3, 0, -1],
  #[1, 0, 0]]

def nextAxis (a : Fin 3) : Fin 3 := a+1

def transformed (i : Fin 23) (a : Fin 3) : Arr :=
  mul (mul inverseBasis[a.val]! (numerator terms[i.val]! a)) basis[(nextAxis a).val]!

def shift (a : Fin 3) (k : Fin 9) : ℤ :=
  (weights[a.val]!)[k.val / 3]! - (weights[(nextAxis a).val]!)[k.val % 3]!

def threshold (q : ℤ) : Nat := ((q+4)/5).toNat

set_option maxRecDepth 100000 in
theorem inverse_bases : ∀ a : Fin 3, mul inverseBasis[a.val]! basis[a.val]! =
    #[1,0,0,0,1,0,0,0,1] := by decide +kernel

set_option maxRecDepth 100000 in
/-- Divisibility encodes 5 v₂(entry) + weight shift ≥ the arrow's listed lower value. -/
theorem entry_bounds : ∀ (i : Fin 23) (a : Fin 3) (k : Fin 9),
    (2 : ℤ)^(threshold ((lower[i.val]!)[a.val]! - shift a k)) ∣ (transformed i a)[k.val]! := by
  decide +kernel

/-- Each numerator term has valuation at least 1/5 before its common denominator 2. -/
theorem sum_bounds : ∀ i : Fin 23,
    1 ≤ (lower[i.val]!)[0]! + (lower[i.val]!)[1]! + (lower[i.val]!)[2]! := by decide +kernel

#print axioms trace_numerator
#print axioms five_trace
#print axioms inverse_bases
#print axioms entry_bounds
#print axioms sum_bounds
end MatrixRank.OptimalPoleExample
