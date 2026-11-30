import proofs.MatrixMultiplicationRank.DirectSumSubstitution

namespace Occupancy
open Module Submodule

variable {F X Y T J K : Type*} [Field F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [Fintype T]

/-- After deleting all factors whose images lie in the chosen subspace, the
remaining endpoint evaluations x span the auxiliary space X. A change to the
retained y factors eliminates exactly dim X further terms from the complement. -/
theorem outside_budget (x : T → X) (y : T → Y) (w : T → J → K → F)
    (target : J → K → Y) (spanning : span F (Set.range x) = ⊤)
    (zeroBlock : ∀ j k, ∑ t, w t j k • x t = 0)
    (keepBlock : ∀ j k, ∑ t, w t j k • y t = target j k)
    (minimum : ℕ) (lower : ∀ (s : Finset T) (v : T → Y),
      (∀ j k, ∑ t ∈ s, w t j k • v t = target j k) → minimum ≤ s.card) :
    minimum + finrank F X ≤ Fintype.card T := by
  obtain ⟨s,v,count,value⟩ :=
    DirectSumSubstitution.remove_spanning_axis x y w target spanning zeroBlock keepBlock
  have := lower s v value
  omega

/-- For a line, restriction modulo the outside endpoint span has rank
3 times its codimension in a three-dimensional space. -/
theorem line_capacity (g e r : ℕ) (len : r ≤ 22)
    (complement : g + e + 15 ≤ r) (inside : 9 ≤ g + 3*e) :
    g ≤ 6 ∧ (g=6 → e=1 ∧ r=22) ∧ (g=5 → e=2 ∧ r=22) ∧
      (r≤21 → g≤4) := by omega

/-- For a plane, the outside complement is a singleton rectangle.
Its inside quotient bounds in codimension zero, one and two are 15,14,11. -/
theorem plane_capacity (g e r : ℕ) (len : r ≤ 22)
    (complement : g + e + 9 ≤ r)
    (full : e=0 → 15 ≤ g) (hyper : e=1 → 14 ≤ g) (pencil : e=2 → 11 ≤ g) :
    g ≤ 11 ∧ (g=11 → e=2 ∧ r=22) ∧ (r≤21 → g≤9) := by omega

/-- Splitting the two-dimensional endpoint of the optimal restricted rectangle
in an eleven-term plane gives two singleton blocks of ordinary rank six. -/
theorem optimal_plane_line (g e : ℕ) (complement : g + e + 6 ≤ 11)
    (full : e=0 → 6 ≤ g) : g ≤ 4 := by omega

/-- The size-eleven plane restriction controls the combined occupancy of any
two distinct lines. The first two summands count disjoint sets of terms. -/
theorem two_lines (a b g : ℕ) (inside : a+b ≤ g) (capacity : g ≤ 11)
    (equality : g=11 → a≤4 ∧ b≤4) : a+b ≤ 10 := by omega

#print axioms outside_budget
#print axioms line_capacity
#print axioms plane_capacity
#print axioms optimal_plane_line
#print axioms two_lines
end Occupancy
