import Init

namespace HollowReduction

abbrev Line := Nat × Nat
abbrev Term := Line × Line × Line

def e (i : Nat) := 2 ^ i
def h (i : Nat) := 7 - e i

def bit (u i : Nat) := u / (2^i) % 2
def dot (u v : Nat) := (bit u 0 * bit v 0 + bit u 1 * bit v 1 + bit u 2 * bit v 2) % 2

def input (i : Nat) : Line :=
  let k := i % 3
  (e k, if i < 3 then e k + e ((k+1)%3) else if i < 6 then e ((k+1)%3) else h k)

def pairing (a t : Line) := dot t.2 a.1 * dot a.2 t.1

def physical (a b c : Line) := dot a.2 c.1 * dot b.2 a.1 * dot c.2 b.1

def triangle (j k l : Nat) : Term := ((e j,h l),(e k,h j),(e l,h k))

def singleton (j : Nat) : Term := ((e j,e j),(7,h j),(e ((j+2)%3),e j))

def rotate (t : Term) : Term := (t.2.1,t.2.2,t.1)

def terms : List Term :=
  [triangle 0 1 2, triangle 0 2 1, triangle 1 0 2, triangle 1 2 0,
   triangle 2 0 1, triangle 2 1 0] ++
  (List.range 3).flatMap fun j => [singleton j, rotate (singleton j), rotate (rotate (singleton j))]

def residual (i j k : Nat) :=
  let a := input i
  let b := input j
  let c := input k
  (physical a b c + (terms.map fun t => pairing t.1 a * pairing t.2.1 b * pairing t.2.2 c).sum) % 2

def atTriple (i j k : Nat) : Bool :=
  let v := residual i j k
  ((i < 6 && j < 6 && k < 6) || v == 0) && v == residual j k i &&
    (i >= 3 || j >= 3 || k >= 3 || (v == 1 && residual (3+i) (3+j) (3+k) == 0))

def atPair (j k : Nat) : Bool :=
  residual (3+k) j k == 0 &&
  (residual 3 j k + residual 4 j k + residual 5 j k) % 2 == (if j < 3 || j == 3+k then 1 else 0)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Boundary, cyclic, and pure-block tests on all 729 physical coefficients. -/
theorem triples : ∀ i j k : Fin 9, atTriple i j k = true := by decide

/-- The two mixed-block equations for each free middle-axis coordinate. -/
theorem pairs : ∀ j : Fin 6, ∀ k : Fin 3, atPair j k = true := by decide

#print axioms triples
#print axioms pairs
def rowBits (m j : Nat) : Nat :=
  match j with
  | 0 => if bit m 0 = 0 then 23 else 39
  | 1 => if bit m 1 = 0 then 39 else 15
  | 2 => if bit m 2 = 0 then 15 else 23
  | 3 => 1
  | 4 => 2
  | _ => 4

/-- The slice at the sum of the three b inputs has only three free bits. -/
theorem slice_bits : ∀ (m : Fin 8) (j k : Fin 6), bit (rowBits m j) k =
    (residual 3 j k + residual 4 j k + residual 5 j k +
      (if j.val < 3 && k.val >= 3 && k.val != 3+j.val then bit m j else 0)) % 2 := by decide

/-- Rows 0, a second selected row, and rows 3,4,5 are independent for every mask. -/
theorem five_independent : ∀ (m : Fin 8) (s : Fin 31),
    let n := s.val + 1
    let second := if m.val % 4 = 1 then 2 else 1
    ((bit n 0 * rowBits m 0) ^^^ (bit n 1 * rowBits m second) ^^^
      (bit n 2 * rowBits m 3) ^^^ (bit n 3 * rowBits m 4) ^^^ (bit n 4 * rowBits m 5) != 0) = true := by decide

#print axioms slice_bits
#print axioms five_independent
end HollowReduction
