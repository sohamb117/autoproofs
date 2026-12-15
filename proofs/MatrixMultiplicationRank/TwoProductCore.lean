import Mathlib.Tactic.Ring

namespace TwoProductCore

variable {R : Type*} [CommRing R]

/-- The eight corners of the factor space of two points can be allocated to the
    two points and their one-factor variations. The six mixed corners are exactly
    the directions represented in the tangent matrix used by the replay. -/
theorem cube_expansion
    (x u y v z w a b c d e f : R) :
    (a*x+b*u)*(c*y+d*v)*(e*z+f*w) =
      (a*c*e)*(x*y*z) + (b*c*e)*(u*y*z) +
      (a*d*e)*(x*v*z) + (a*c*f)*(x*y*w) +
      (b*d*f)*(u*v*w) + (a*d*f)*(x*v*w) +
      (b*c*f)*(u*y*w) + (b*d*e)*(u*v*z) := by ring

/-- Each variation in the second direction has just one free projected coordinate
    after quotienting by a pivot in the original direction. -/
theorem quotient_line (a b : R) (u v : Fin 9 → R) (pivot j k : Fin 9) :
    let t := fun i => a*u i+b*v i
    (u pivot * t j - t pivot * u j) * (u pivot * v k - v pivot * u k) =
    (u pivot * t k - t pivot * u k) * (u pivot * v j - v pivot * u j) := by
  dsimp
  ring

#print axioms cube_expansion
#print axioms quotient_line
end TwoProductCore
