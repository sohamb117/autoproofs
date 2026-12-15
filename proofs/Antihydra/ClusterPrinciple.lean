import proofs.Antihydra.ClusterArithmetic

namespace Antihydra.ClusterPrinciple

/-- The part of a positive natural number outside the primes 2 and 3,
    expressed as the three-place absolute-value product. -/
def defect (u : ℕ) : ℚ := (u:ℚ)*padicNorm 2 u*padicNorm 3 u

/-- Product of the unnormalized linear forms at infinity, two and three.
    At two the sum replaces the leading coordinate. -/
def rawProduct {k : ℕ} (B : ℕ) (w : Fin k → ℕ) : ℚ :=
  (B:ℚ)*padicNorm 3 B*padicNorm 2 ((B:ℚ)+∑ i, (w i:ℚ)) * ∏ i, defect (w i)

/-- Uniform comparison of positive coordinates under a power saving.
    The constant can depend on the dimension and the saving. -/
def PositiveCoordinateGap : Prop :=
  ∀ (k m : ℕ), 0 < k → 0 < m → ∃ A : ℕ, ∀ B (w : Fin k → ℕ),
    0 < B → (∀ i, 0 < w i ∧ w i ≤ B) → (∃ i a b, w i = 2^a*3^b) →
    (rawProduct B w)^m*(B:ℚ) ≤ 1 → ∀ i, B ≤ A*w i

end Antihydra.ClusterPrinciple
