import conjectures.MaximumDegreeDeletion.Connectivity

namespace Autoproofs.Fano

theorem conjecture_2_3_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside maximum a ∧
      ¬ (i ≤ a + 2 * inducedEdgeCount maximum / 3) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.1, by decide +kernel⟩

/-- The catalogue places the factor 2 outside the floor. The same graph refutes that wording. -/
theorem catalogue_422a_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside maximum a ∧
      ¬ (i ≤ a + 2 * (inducedEdgeCount maximum / 3)) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.1, by decide +kernel⟩

end Autoproofs.Fano
