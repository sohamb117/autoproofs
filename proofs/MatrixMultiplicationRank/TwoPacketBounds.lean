import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Dedup

/-! A simple coordinate cycle visits each physical three-space at most three
times. This checks its possible imbalance vectors and the primitive weighted
lengths of two- and three-cycle positive dependences. -/
namespace TwoPacketBounds

structure Cycle where
  trips : Nat
  first : Int
  second : Int
  deriving Repr, DecidableEq

/-- A cycle with t trips can use the selected packet between zero and t
times on each of the three arrow types. -/
def cycle (t x y z : Nat) : Cycle := ⟨t, (x : Int) - z, (y : Int) - z⟩

def cycles : List Cycle := ([1,2,3].flatMap fun t =>
  (List.range (t+1)).flatMap fun x =>
    (List.range (t+1)).flatMap fun y =>
      (List.range (t+1)).map fun z => cycle t x y z).dedup

theorem covered {t x y z : Nat} (ht : t = 1 ∨ t = 2 ∨ t = 3)
    (hx : x ≤ t) (hy : y ≤ t) (hz : z ≤ t) : cycle t x y z ∈ cycles := by
  simp only [cycles, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨t, ?_, x, by omega, y, by omega, z, by omega, rfl⟩
  rcases ht with rfl | rfl | rfl <;> simp

def det (a b : Cycle) : Int := a.first*b.second - a.second*b.first

/-- Zero denotes an inadmissible pair. For opposite nonzero vectors, take
the coefficients on either nonzero coordinate and divide by their gcd. -/
def pairTotal (a b : Cycle) : Nat :=
  if det a b = 0 ∧ a.first*b.first + a.second*b.second < 0 then
    let u := (if a.first = 0 then b.second else b.first).natAbs
    let v := (if a.first = 0 then a.second else a.first).natAbs
    (a.trips*u + b.trips*v) / u.gcd v
  else 0

/-- Zero denotes an inadmissible triple. The signed minors give the integer
kernel vector of the imbalance matrix. -/
def tripleTotal (a b c : Cycle) : Nat :=
  let u := det b c
  let v := det c a
  let w := det a b
  if (0 < u ∧ 0 < v ∧ 0 < w) ∨ (u < 0 ∧ v < 0 ∧ w < 0) then
    (a.trips*u.natAbs + b.trips*v.natAbs + c.trips*w.natAbs) /
      ((u.natAbs.gcd v.natAbs).gcd w.natAbs)
  else 0

def pairTotals : List Nat := [0,2,3,4,5,6,7,8,9,12,15]

theorem cycle_count : cycles.length = 63 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pair_check : cycles.all (fun a => cycles.all fun b =>
    pairTotals.contains (pairTotal a b)) = true := by decide +kernel

theorem pair_bound {a b : Cycle} (ha : a ∈ cycles) (hb : b ∈ cycles) :
    pairTotal a b ∈ pairTotals := by
  simpa using List.all_eq_true.mp (List.all_eq_true.mp pair_check a ha) b hb

/-- Only the 18 boundary vectors of the largest hexagon can appear in a
triangle whose raw weighted determinant sum exceeds 63. -/
def wide (a : Cycle) : Bool :=
  max a.first.natAbs (max a.second.natAbs (a.first-a.second).natAbs) == 3

private theorem trip_cap : cycles.all (fun a => decide (a.trips ≤ 3)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem det_check : cycles.all (fun a => cycles.all fun b =>
    decide ((det a b).natAbs ≤ if wide a && wide b then 9 else 6)) = true := by
  decide +kernel

def boundary : List Cycle := cycles.filter wide

theorem boundary_count : boundary.length = 18 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem boundary_check : boundary.all (fun a => boundary.all fun b =>
    boundary.all fun c => decide (tripleTotal a b c ≤ 66)) = true := by
  decide +kernel

private theorem det_cap {a b : Cycle} (ha : a ∈ cycles) (hb : b ∈ cycles) :
    (det a b).natAbs ≤ if wide a && wide b then 9 else 6 := by
  simpa using List.all_eq_true.mp (List.all_eq_true.mp det_check a ha) b hb

theorem triple_bound {a b c : Cycle} (ha : a ∈ cycles) (hb : b ∈ cycles) (hc : c ∈ cycles) :
    tripleTotal a b c ≤ 66 := by
  have size {l : Cycle} (hl : l ∈ cycles) : l.trips ≤ 3 := by
    simpa using List.all_eq_true.mp trip_cap l hl
  have outside :
      tripleTotal a b c ≤ 3*(det b c).natAbs + 3*(det c a).natAbs + 3*(det a b).natAbs := by
    unfold tripleTotal
    dsimp only
    split
    · exact (Nat.div_le_self _ _).trans
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (size ha))
          (Nat.mul_le_mul_right _ (size hb))) (Nat.mul_le_mul_right _ (size hc)))
    · exact Nat.zero_le _
  have hbc := det_cap hb hc
  have hca := det_cap hc ha
  have hab := det_cap ha hb
  cases h₁ : wide a <;> cases h₂ : wide b <;> cases h₃ : wide c <;>
    simp only [h₁,h₂,h₃, Bool.and_false, Bool.false_and, Bool.true_and, if_true,
      Bool.false_eq_true, if_false] at hbc hca hab
  all_goals first | omega | skip
  have wa : a ∈ boundary := List.mem_filter.mpr ⟨ha,h₁⟩
  have wb : b ∈ boundary := List.mem_filter.mpr ⟨hb,h₂⟩
  have wc : c ∈ boundary := List.mem_filter.mpr ⟨hc,h₃⟩
  simpa using List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp boundary_check a wa) b wb) c wc

#print axioms covered
#print axioms cycle_count
#print axioms pair_bound
#print axioms triple_bound
end TwoPacketBounds
