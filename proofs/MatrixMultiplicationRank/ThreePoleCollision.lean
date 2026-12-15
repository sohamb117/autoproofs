import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two Taylor scales for three mutually coalescing dyadic products. The
two numerator units remaining after division are retained in the identity. -/
namespace ThreePoleCollision

variable {R : Type*} [CommRing R]

def moved (d e h x u v : R) : R := x - d*h*u + d*e*v

def firstOrder (d e h x y z a b c u v w : R) : R :=
  u * moved d e h y b v * moved d e h z c w +
  (x-d*h*a) * v * moved d e h z c w +
  (x-d*h*a) * (y-d*h*b) * w

def secondOrder (x y z a b c : R) : R := a*b*z + a*y*c + x*b*c

/-- The zeroth and linear moments are separately divisible by de. The quadratic
and cubic moments have common scale d, with the two displayed unit factors. -/
theorem weighted_chart (d e h t x y z a b c u v w : R) :
    moved d e h x a u * moved d e h y b v * moved d e h z c w +
      (d*e*t-1-d*h)*x*y*z + d*h*(x+a)*(y+b)*(z+c) =
    d*e*(t*x*y*z + firstOrder d e h x y z a b c u v w) +
      d*h*(1+d*h)*secondOrder x y z a b c +
      d*h*(1-d^2*h^2)*a*b*c := by
  unfold moved firstOrder secondOrder
  simp only [moved]
  ring

/-- At a normalized pivot in the third factor, this is exactly the divisibility
of the product of the other two displacements, after cancelling the first scale. -/
theorem pair_divides [IsDomain R] (d e h a b rhs ordinary inv : R) (hd : d ≠ 0)
    (hu : h*(1+d*h)*inv = 1)
    (hpair : (d*e)*rhs = (d*e)*ordinary + d*h*(1+d*h)*a*b) :
    a*b = e*(inv*(rhs-ordinary)) := by
  have hc : e*(rhs-ordinary) = (h*(1+d*h))*(a*b) := by
    apply mul_left_cancel₀ hd
    linear_combination hpair
  linear_combination -(a*b)*hu - inv*hc

theorem triangle_half (s t u l : Nat)
    (h₁ : s+t = l) (h₂ : t+u = l) (h₃ : u+s = l) :
    s = t ∧ t = u ∧ l = 2*s := by omega

#print axioms weighted_chart
#print axioms pair_divides
#print axioms triangle_half
end ThreePoleCollision
