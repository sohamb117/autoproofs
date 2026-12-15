import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace DyadicTriple

variable {R I J K : Type*} [CommRing R]

/-- Cramer's rule for two simultaneous divisibility constraints, using a unit minor. -/
theorem factor_differences
    (x₁ x₂ : I → R) (p q : I) (u d : R)
    (hu : (x₁ p * x₂ q - x₂ p * x₁ q) * u = 1)
    (f g : J → R) (rhs : I → J → R)
    (h : ∀ i j, x₁ i * f j + x₂ i * g j = d * rhs i j) :
    ∃ b₁ b₂ : J → R, (∀ j, f j = d * b₁ j) ∧ (∀ j, g j = d * b₂ j) := by
  refine ⟨fun j => (x₂ q * rhs p j - x₂ p * rhs q j) * u,
          fun j => (x₁ p * rhs q j - x₁ q * rhs p j) * u, ?_, ?_⟩
  · intro j
    linear_combination (x₂ q * u) * h p j - (x₂ p * u) * h q j - f j * hu
  · intro j
    linear_combination (x₁ p * u) * h q j - (x₁ q * u) * h p j - g j * hu

/-- The integral divided tensor for a triple whose residues differ only in the first axis. -/
def chart (d A x₁ x₂ y z b₁ b₂ c₁ c₂ : R) : R :=
  A*y*z + x₁*b₁*z + x₂*b₂*z + x₁*y*c₁ + x₂*y*c₂ +
    d*(x₁*b₁*c₁ + x₂*b₂*c₂)

theorem normalized_triple [IsDomain R]
    (d : R) (hd : d ≠ 0) (x₁ x₂ x₃ : I → R) (Y₁ Y₂ y : J → R) (Z₁ Z₂ z : K → R)
    (D : I → J → K → R) (j₀ : J) (k₀ : K) (p q : I) (u : R)
    (hu : (x₁ p * x₂ q - x₂ p * x₁ q) * u = 1)
    (hY₁ : Y₁ j₀ = 1) (hY₂ : Y₂ j₀ = 1) (hy : y j₀ = 1)
    (hZ₁ : Z₁ k₀ = 1) (hZ₂ : Z₂ k₀ = 1) (hz : z k₀ = 1)
    (h : ∀ i j k, x₁ i*Y₁ j*Z₁ k + x₂ i*Y₂ j*Z₂ k + x₃ i*y j*z k = d*D i j k) :
    ∃ (A : I → R) (b₁ b₂ : J → R) (c₁ c₂ : K → R),
      (∀ i, x₁ i+x₂ i+x₃ i = d*A i) ∧
      (∀ j, Y₁ j-y j = d*b₁ j) ∧ (∀ j, Y₂ j-y j = d*b₂ j) ∧
      (∀ k, Z₁ k-z k = d*c₁ k) ∧ (∀ k, Z₂ k-z k = d*c₂ k) ∧
      ∀ i j k, D i j k = chart d (A i) (x₁ i) (x₂ i) (y j) (z k) (b₁ j) (b₂ j) (c₁ k) (c₂ k) := by
  let A := fun i => D i j₀ k₀
  have hA (i : I) : x₁ i+x₂ i+x₃ i = d*A i := by
    simpa [A,hY₁,hY₂,hy,hZ₁,hZ₂,hz] using h i j₀ k₀
  have hY (i : I) (j : J) :
      x₁ i*(Y₁ j-y j) + x₂ i*(Y₂ j-y j) = d*(D i j k₀ - A i*y j) := by
    have row := h i j k₀
    simp only [hZ₁,hZ₂,hz,mul_one] at row
    linear_combination row - y j * hA i
  have hZ (i : I) (k : K) :
      x₁ i*(Z₁ k-z k) + x₂ i*(Z₂ k-z k) = d*(D i j₀ k - A i*z k) := by
    have row := h i j₀ k
    simp only [hY₁,hY₂,hy,mul_one] at row
    linear_combination row - z k * hA i
  obtain ⟨b₁,b₂,hb₁,hb₂⟩ := factor_differences x₁ x₂ p q u d hu _ _ _ hY
  obtain ⟨c₁,c₂,hc₁,hc₂⟩ := factor_differences x₁ x₂ p q u d hu _ _ _ hZ
  refine ⟨A,b₁,b₂,c₁,c₂,hA,hb₁,hb₂,hc₁,hc₂,?_⟩
  intro i j k
  apply mul_left_cancel₀ hd
  rw [← h]
  have h₁ : Y₁ j = y j+d*b₁ j := by linear_combination hb₁ j
  have h₂ : Y₂ j = y j+d*b₂ j := by linear_combination hb₂ j
  have h₃ : Z₁ k = z k+d*c₁ k := by linear_combination hc₁ k
  have h₄ : Z₂ k = z k+d*c₂ k := by linear_combination hc₂ k
  rw [h₁,h₂,h₃,h₄]
  unfold chart
  linear_combination (y j*z k) * hA i

variable {F : Type*} [CommRing F]

/-- Pair a coefficient vector with an element of the square-zero algebra F ⊕ F². -/
def pairing (a b c : F) (v : TrivSqZeroExt F (F × F)) : F :=
  a*v.fst + b*v.snd.1 + c*v.snd.2

def coords (a b c : F) : TrivSqZeroExt F (F × F) := (a,b,c)

/-- Reduction of the divided triple factors through the multiplication tensor
    of the three-dimensional algebra with two square-zero directions. -/
theorem residue_square_zero (φ : R →+* F) (d : R) (hd : φ d = 0)
    (A x₁ x₂ y z b₁ b₂ c₁ c₂ : R) :
    φ (chart d A x₁ x₂ y z b₁ b₂ c₁ c₂) =
      pairing (φ A) (φ x₁) (φ x₂)
        (coords (φ y) (φ b₁) (φ b₂) * coords (φ z) (φ c₁) (φ c₂)) := by
  change φ (chart d A x₁ x₂ y z b₁ b₂ c₁ c₂) =
    φ A * (φ y * φ z) + φ x₁ * (φ y * φ c₁ + φ b₁ * φ z) +
    φ x₂ * (φ y * φ c₂ + φ b₂ * φ z)
  simp only [chart,map_add,map_mul,hd,zero_mul,add_zero]
  ring

#print axioms factor_differences
#print axioms normalized_triple
#print axioms residue_square_zero

end DyadicTriple
