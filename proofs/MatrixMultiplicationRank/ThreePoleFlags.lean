import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! All seven possible common factors of each of three binary three-spaces
lie on an explicitly transformed plane of quotient rank at least 21. -/
namespace ThreePoleFlags

abbrev M := Matrix (Fin 3) (Fin 3) (ZMod 2)

def decode (v : Nat) : M := fun i j => if v.testBit (3 * i.val + j.val) then 1 else 0

inductive Plane | c485 | c487 | c490
  deriving DecidableEq

def Plane.points : Plane → List M
  | .c485 => [decode 10, decode 20, decode 30]
  | .c487 => [decode 10, decode 84, decode 94]
  | .c490 => [decode 10, decode 275, decode 281]

structure Witness where
  plane : Plane
  left : Nat
  right : Nat
  transpose : Bool := false

def Witness.points (w : Witness) : List M :=
  w.plane.points.map fun x =>
    decode w.left * (if w.transpose then x.transpose else x) * decode w.right

def Witness.valid (w : Witness) (U : List M) (y : M) : Bool :=
  decide ((decode w.left).det ≠ 0) && decide ((decode w.right).det ≠ 0) &&
    w.points.contains y && w.points.all U.contains

structure Case where
  points : List M
  witnesses : List Witness

def cases : List Case := [
  ⟨[10,20,30,35,41,55,61].map decode,
    [⟨.c485,318,372,false⟩, ⟨.c485,318,474,false⟩, ⟨.c485,318,213,false⟩]⟩,
  ⟨[10,84,94,163,169,247,253].map decode,
    [⟨.c487,311,409,false⟩, ⟨.c487,318,282,false⟩, ⟨.c487,317,403,false⟩]⟩,
  ⟨[10,84,94,164,174,240,250].map decode,
    [⟨.c487,311,409,false⟩, ⟨.c490,498,372,true⟩, ⟨.c487,500,174,false⟩]⟩]

set_option maxHeartbeats 0 in
theorem checked : cases.all (fun c => c.points.all fun y =>
    c.witnesses.any fun w => w.valid c.points y) = true := by decide +kernel

/-- An explicit left/right equivalence, possibly with transposition, exhibits a
forbidden plane through each listed center, inside the given three-space. -/
theorem covered {c : Case} (h : c ∈ cases) {y : M} (hy : y ∈ c.points) :
    ∃ w ∈ c.witnesses, (decode w.left).det ≠ 0 ∧ (decode w.right).det ≠ 0 ∧
      y ∈ w.points ∧ ∀ v ∈ w.points, v ∈ c.points := by
  have h' := (List.all_eq_true.mp (List.all_eq_true.mp checked c h)) y hy
  obtain ⟨w, hw, hv⟩ := List.any_eq_true.mp h'
  exact ⟨w, hw, by simpa [Witness.valid, and_assoc] using hv⟩

#print axioms covered
end ThreePoleFlags
