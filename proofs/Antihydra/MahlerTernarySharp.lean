import proofs.Antihydra.HaltingResidualExample

namespace Antihydra.MahlerTernarySharp

open RealFiberCover AcceleratedTerminalForest
open private trace from proofs.Antihydra.HaltingResidualExample

/-- Seven-round deadline attained by an ordinary seed. At
sampled time one the credit is two and the current bit is zero, so the
corrected observation equals 9/4 times its unscaled real tail. The next
thirteen genuine digits force that observation below the lower threshold
for every possible terminal residual in the unit interval. -/
theorem integer_example :
    credit 1 1806=2 ∧ height 1 1806%2=1 ∧ (∀ i : Fin 10, 0≤credit i 1806) ∧
    credit 10 1806 = -1 ∧
    ∀ z : ℝ, z≤1 →
      (9/4:ℝ)*backward (trace 13 (height 1 1806)) z<4/9 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro z bound
  let w := trace 13 (height 1 1806)
  change (9/4:ℝ)*backward w z<4/9
  have h := affine w z
  have facts : w.length=13 ∧ payload w=306180 := by decide
  rw [facts.1,facts.2] at h
  norm_num at h
  linarith

#print axioms integer_example

end Antihydra.MahlerTernarySharp
