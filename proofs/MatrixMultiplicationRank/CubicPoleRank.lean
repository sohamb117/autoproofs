import Mathlib.Tactic.Ring

/-! Explicit ordinary products for the cubic collision tensor and its one-
and two-axis compressions. The identities specialize to the binary residue. -/
namespace CubicPoleRank

variable {R : Type*} [CommRing R]

/-- The coefficient of t² in x(t)y(t)z(t) modulo t³. Coordinate subscripts
denote powers of t and all three inputs use the same order. -/
def triangle (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : R) : R :=
  x₂*y₀*z₀ + x₀*y₂*z₀ + x₀*y₀*z₂ + x₁*y₁*z₀ + x₁*y₀*z₁ + x₀*y₁*z₁

/-- The full triangle is the sum of five products of linear forms. -/
theorem five_products (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : R) :
    triangle x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ =
      x₀*y₀*(z₂-z₁) + x₁*y₁*(z₀-z₁) + (x₀+x₁)*(y₀+y₁)*z₁ +
      x₂*y₀*z₀ + x₀*y₂*z₀ := by
  unfold triangle
  ring

/-- Any relation on the quadratic coordinate of the first axis leaves a
four-product expansion. The shifted y and z coordinates keep the other
two axes independent. -/
theorem four_products (α β x₀ x₁ y₀ y₁ y₂ z₀ z₁ z₂ : R) :
    triangle x₀ x₁ (α*x₀+β*x₁) y₀ y₁ y₂ z₀ z₁ z₂ =
      let y₁' := y₁ + β*y₀
      let z₂' := z₂ + α*z₀ - β*z₁
      x₀*y₀*z₂' + x₁*(y₀-y₁')*z₁ + (x₀+x₁)*y₁'*(z₀+z₁) +
      x₀*(y₂-y₁')*z₀ := by
  dsimp [triangle]
  ring

/-- After compressing two axes, the three product matrices are
x₀y₀, x₁'y₁' and (x₀+x₁')(y₀+y₁'). -/
theorem three_products (α β γ δ x₀ x₁ y₀ y₁ z₀ z₁ z₂ : R) :
    triangle x₀ x₁ (α*x₀+β*x₁) y₀ y₁ (γ*y₀+δ*y₁) z₀ z₁ z₂ =
      let x₁' := x₁ + δ*x₀
      let y₁' := y₁ + β*y₀
      x₀*y₀*(z₂+(α+γ-β*δ)*z₀-(1+δ+β)*z₁) + x₁'*y₁'*(z₀-z₁) +
      (x₀+x₁')*(y₀+y₁')*z₁ := by
  dsimp [triangle]
  ring

/-- Two ordinary products leave a single Segre tangent. Over the binary field
the terminal subtraction is addition. -/
theorem tangent_plus_two (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : R) :
    triangle x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ =
      (x₂-x₁-x₀)*y₀*z₀ + x₀*(y₂-y₁)*z₀ + x₀*y₀*(z₂-z₁) +
      (x₀+x₁)*(y₀+y₁)*(z₀+z₁) - x₁*y₁*z₁ := by
  unfold triangle
  ring

#print axioms tangent_plus_two
#print axioms five_products
#print axioms four_products
#print axioms three_products
end CubicPoleRank
