import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scheme 28 of the pinned Perminov corpus; terms 0, 1, 2, 7, 15, 20.
All indices are zero-based. The companion Python script obtains these five
slice coordinates directly from the six published factors in each mode. -/
namespace Example28
variable {F : Type*} [Field F]
abbrev V (F : Type*) := Fin 5 → F
abbrev W (F : Type*) := Fin 4 → Fin 4 → F

def slice (x : V F) : W F :=
  ![![x 0+x 3,0,-x 4,x 3], ![0,x 1,0,0],
    ![-x 3,0,x 2+x 4,-x 3], ![0,0,0,x 3]]

def minor (M : W F) (i j k l : Fin 4) : F :=
  M i k*M j l - M i l*M j k

theorem slice_injective : Function.Injective (slice (F := F)) := by
  intro x y h
  have h00 := congrArg (fun M : W F => M 0 0) h
  have h02 := congrArg (fun M : W F => M 0 2) h
  have h03 := congrArg (fun M : W F => M 0 3) h
  have h11 := congrArg (fun M : W F => M 1 1) h
  have h22 := congrArg (fun M : W F => M 2 2) h
  change x 0+x 3=y 0+y 3 at h00
  change -x 4= -y 4 at h02
  have h4 := neg_injective h02
  change x 3=y 3 at h03
  change x 1=y 1 at h11
  change x 2+x 4=y 2+y 4 at h22
  funext i
  fin_cases i
  · change x 0 = y 0
    linear_combination h00-h03
  · exact h11
  · change x 2 = y 2
    linear_combination h22-h4
  · exact h03
  · exact h4

theorem square_identity (x : V F) :
    x 3 ^ 2 = minor (slice x) 0 2 0 3 + minor (slice x) 0 3 0 3 := by
  change x 3 ^ 2 = ((x 0+x 3)*(-x 3)-x 3*(-x 3)) + ((x 0+x 3)*x 3-x 3*0)
  ring

theorem simple_slices_in_hyperplane (x : V F) (a b : Fin 4 → F)
    (h : ∀ i j, slice x i j = a i*b j) : x 3 = 0 := by
  have hz (i j k l : Fin 4) : minor (slice x) i j k l = 0 := by
    simp only [minor,h]
    ring
  have hs : x 3 ^ 2 = 0 := by rw [square_identity, hz, hz, add_zero]
  exact pow_eq_zero hs

theorem hyperplane_proper : ∃ x : V F, x 3 ≠ 0 :=
  ⟨![0,0,0,1,0], (one_ne_zero : (1 : F) ≠ 0)⟩

#print axioms slice_injective
#print axioms square_identity
#print axioms simple_slices_in_hyperplane
#print axioms hyperplane_proper
end Example28
