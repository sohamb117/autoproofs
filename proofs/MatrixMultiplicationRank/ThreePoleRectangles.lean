import Mathlib.Data.Matrix.Notation

/-! When precisely one physical index space splits, the other two incident
factor axes determine the rectangular block of each nonzero homogeneous product.
These finite incidence checks use that a repeated factor on either incident
axis has the same block label in every product in which it occurs. -/
namespace ThreePoleRectangles

abbrev Ax := Fin 3

/-- Each row lists the three factor labels of one square-zero product:
Ayz, p b₁ z, q b₂ z, p y c₁, q y c₂. Labels on different axes are unrelated. -/
def squareFactors : Fin 5 → Ax → Fin 3 :=
  ![![0,0,0], ![1,1,0], ![2,2,0], ![1,0,1], ![2,0,2]]

/-- The cubic products are the three second corrections and the three
quadratic edges of the coefficient-of-t² trilinear form. -/
def cubicFactors : Fin 6 → Ax → Fin 3 :=
  ![![2,0,0], ![0,2,0], ![0,0,2], ![1,1,0], ![1,0,1], ![0,1,1]]

def cubicLive (correction : Ax → Bool) : Fin 6 → Bool :=
  ![correction 0, correction 1, correction 2, true, true, true]

/-- The omitted axis is the unique arrow not incident to the split vertex. -/
def consistent {n : Nat} (omitted : Ax) (factors : Fin n → Ax → Fin 3)
    (live block : Fin n → Bool) : Prop :=
  ∀ i j, live i = true → live j = true → ∀ a, a ≠ omitted →
    factors i a = factors j a → block i = block j

instance {n : Nat} (omitted : Ax) (factors : Fin n → Ax → Fin 3)
    (live block : Fin n → Bool) : Decidable (consistent omitted factors live block) := by
  unfold consistent
  infer_instance

set_option maxHeartbeats 0 in
/-- Every one of the five square-zero terms has the same block. -/
theorem square_routing : ∀ (omitted : Ax) (block : Fin 5 → Bool),
    consistent omitted squareFactors (fun _ => true) block →
    ∀ i, block i = block 0 := by decide +kernel

set_option maxHeartbeats 0 in
/-- The three edge terms always survive and every surviving correction is
in their block, even if an arbitrary subset of the corrections vanishes. -/
theorem cubic_routing : ∀ (omitted : Ax) (correction : Ax → Bool) (block : Fin 6 → Bool),
    consistent omitted cubicFactors (cubicLive correction) block →
    ∀ i, cubicLive correction i = true → block i = block 3 := by decide +kernel

/-- Two 96-bit packed rows from the externally verified RT.K3eD_Cls.CL table. -/
def row248 : Nat := 0x20202020200e5
def row249 : Nat := 0x10202820200e5

def dot9 (m n : Nat) : Nat :=
  ((List.range 9).map fun i => if m.testBit i && n.testBit i then 1 else 0).sum % 2

def inRow (word m : Nat) : Bool :=
  (List.range (word % 16)).all fun i => dot9 m ((word / 2^(9+9*i)) % 512) == 0

set_option maxHeartbeats 0 in
/-- Both lower-bound fields are 14. Their kernels are exactly a complete
physical row together with, respectively, the rank-one point 8 or rank-two
point 80 on the two surviving rows. The source-table identification is external. -/
theorem decode_points :
    (row248 / 16) % 32 = 14 ∧ (row249 / 16) % 32 = 14 ∧
    ∀ m : Fin 512,
      (inRow row248 m = true ↔ m.val / 8 = 0 ∨ m.val / 8 = 1) ∧
      (inRow row249 m = true ↔ m.val / 8 = 0 ∨ m.val / 8 = 10) := by decide +kernel

#print axioms square_routing
#print axioms cubic_routing
#print axioms decode_points
end ThreePoleRectangles
