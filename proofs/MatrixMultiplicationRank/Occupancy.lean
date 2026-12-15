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

/-- A simple pair expanded in pairs whose second factors form a basis can use
only basis indices with the same projective first factor. -/
theorem paired_basis_directions {H V A : Type*} [Fintype H] [DecidableEq H]
    [AddCommGroup V] [Module F V] [AddCommGroup A] [Module F A]
    (b : Basis H F V) (u : H → A) (a : A) (c : V) (k : H → F)
    (paired : ∀ l : V →ₗ[F] F, l c • a = ∑ i, (k i * l (b i)) • u i)
    (j : H) (used : b.repr c j ≠ 0) : ∃ s : F, a = s • u j := by
  have eq := paired (b.coord j)
  have coeff : b.repr c j • a = k j • u j := by
    simpa [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, mul_ite, ite_smul] using eq
  refine ⟨(b.repr c j)⁻¹ * k j, ?_⟩
  calc
    a = (b.repr c j)⁻¹ • (b.repr c j • a) := by rw [smul_smul,inv_mul_cancel₀ used,one_smul]
    _ = _ := by rw [coeff,smul_smul]

/-- In the two-direction case each group's common last factor can be
annihilated separately, leaving an ordinary hyperplane of rank at least 14. -/
theorem two_classes_of_four (n₁ n₂ : ℕ) (firstCap : n₁ ≤ 4) (secondCap : n₂ ≤ 4)
    (firstHyperplane : 14 + 1 ≤ 11 + n₂) (secondHyperplane : 14 + 1 ≤ 11 + n₁) :
    n₁ = 4 ∧ n₂ = 4 := by omega

#print axioms paired_basis_directions
#print axioms two_classes_of_four
#print axioms outside_budget
#print axioms line_capacity
#print axioms plane_capacity
#print axioms optimal_plane_line
#print axioms two_lines
end Occupancy
