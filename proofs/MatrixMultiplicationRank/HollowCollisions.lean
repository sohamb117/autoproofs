import Mathlib.Tactic.Ring

namespace HollowCollisions
variable {R : Type*} [CommRing R]

/-- An invertible projective pivot identifies the individual coordinates in the quotient ring. -/
theorem unit_pivot (u v a b : R) (inverse : v*u=1) (same : u*a=u*b) : a=b := calc
  a = (v*u)*a := by rw [inverse,one_mul]
  _ = v*(u*a) := mul_assoc _ _ _
  _ = v*(u*b) := by rw [same]
  _ = (v*u)*b := (mul_assoc _ _ _).symm
  _ = b := by rw [inverse,one_mul]

/-- The integral sum of a pair with matching primitive factors has a first-order
part and a remainder divisible by the additional common pole denominator. -/
theorem tangent_identity (u v t s a b c da db dc : R) (weights : u+v=t*s) :
    u*(a*b*c) + v*((a+t*da)*(b+t*db)*(c+t*dc)) =
      t*((s*a+v*da)*b*c + a*(v*db)*c + a*b*(v*dc) +
        t*v*(da*db*c + da*b*dc + a*db*dc + t*da*db*dc)) := by
  have hu : u = t*s-v := by rw [← weights]; ring
  rw [hu]
  ring

#print axioms unit_pivot
#print axioms tangent_identity
end HollowCollisions
