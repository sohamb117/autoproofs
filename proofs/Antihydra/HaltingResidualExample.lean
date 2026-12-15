import proofs.Antihydra.RealFiberCover

namespace Antihydra.HaltingResidualExample

open RealFiberCover AcceleratedTerminalForest

private def trace : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,h => (h%2==0)::trace n (3*h/2)

private def sample := trace 16 9

/-- Starting at height six, round one has height nine and still has two
    credits. Every continuation of the next sixteen true digits satisfies
    the wider threshold and lies strictly above 9/19. -/
theorem example_six :
    height 1 6=9 ∧ credit 1 6=2 ∧ credit 4 6=(-1) ∧
    ∀ z : ℝ, 0≤z → z≤1 →
      (9:ℝ)/19 < (9/4:ℝ)*backward sample z ∧ (9/4:ℝ)*backward sample z<13/27 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro z lo hi
  have e := affine sample z
  have facts : sample.length=16 ∧ payload sample=9127416 := by decide
  rw [facts.1,facts.2] at e
  norm_num at e
  constructor <;> linarith

#print axioms example_six

end Antihydra.HaltingResidualExample
