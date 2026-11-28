import conjectures.MaximumDegreeDeletion.Connectivity

namespace Autoproofs.Fano

theorem conjecture_2_7_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside large a ∧
      ¬ (i ≤ a + 2 * inducedMaximumDegree large / 3) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.2.1, by decide +kernel⟩

theorem catalogue_422c_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside large a ∧
      ¬ (i ≤ a + 2 * (inducedMaximumDegree large / 3)) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.2.1, by decide +kernel⟩

end Autoproofs.Fano
