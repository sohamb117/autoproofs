import proofs.MatrixMultiplicationRank.DyadicTriple

/-! The divided chart for two most singular terms and a third term of lower pole
order. Its denominators are recorded separately on the two moving factor pairs. -/
namespace ThreePoleUnequal

variable {R I J K : Type*} [CommRing R] [IsDomain R]

/-- Invert the unweighted two-column minor before cancelling the extra factor
of the less singular summand. -/
theorem two_rates (x₁ x₃ : I → R) (p q : I) (u d e : R) (hd : d ≠ 0)
    (hu : (x₁ p * x₃ q - x₃ p * x₁ q) * u = 1)
    (f g : J → R) (rhs : I → J → R)
    (h : ∀ i j, x₁ i * f j + x₃ i * (d * g j) = (d * e) * rhs i j) :
    ∃ b₁ b₃ : J → R, (∀ j, f j = (d * e) * b₁ j) ∧
      ∀ j, g j = e * b₃ j := by
  obtain ⟨b₁, b₃, hb₁, hb₃⟩ :=
    DyadicTriple.factor_differences x₁ x₃ p q u (d * e) hu f (fun j => d * g j) rhs h
  exact ⟨b₁, b₃, hb₁, fun j => mul_left_cancel₀ hd ((hb₃ j).trans (mul_assoc _ _ _))⟩

variable {S : Type*} [CommRing S]

/-- The two mixed terms in the divided chart carry the two different rates. -/
def chart (d e A x₁ x₃ y z b₁ b₃ c₁ c₃ : S) : S :=
  A*y*z + x₁*b₁*z + x₃*b₃*z + x₁*y*c₁ + x₃*y*c₃ +
    (d*e)*(x₁*b₁*c₁) + e*(x₃*b₃*c₃)

/-- Normalize the common second- and third-factor pivots to one. A unit minor
in the first and third unweighted first factors separates their variations. -/
theorem normalized_unequal (d e : R) (hd : d ≠ 0) (he : e ≠ 0)
    (x₁ x₂ x₃ : I → R) (Y₁ y Y₃ : J → R) (Z₁ z Z₃ : K → R)
    (D : I → J → K → R) (j₀ : J) (k₀ : K) (p q : I) (u : R)
    (hu : (x₁ p * x₃ q - x₃ p * x₁ q) * u = 1)
    (hY₁ : Y₁ j₀ = 1) (hy : y j₀ = 1) (hY₃ : Y₃ j₀ = 1)
    (hZ₁ : Z₁ k₀ = 1) (hz : z k₀ = 1) (hZ₃ : Z₃ k₀ = 1)
    (h : ∀ i j k, x₁ i * Y₁ j * Z₁ k + x₂ i * y j * z k +
      d * x₃ i * Y₃ j * Z₃ k = (d * e) * D i j k) :
    ∃ (A : I → R) (b₁ b₃ : J → R) (c₁ c₃ : K → R),
      (∀ i, x₁ i + x₂ i + d*x₃ i = (d*e)*A i) ∧
      (∀ j, Y₁ j - y j = (d*e)*b₁ j) ∧ (∀ j, Y₃ j - y j = e*b₃ j) ∧
      (∀ k, Z₁ k - z k = (d*e)*c₁ k) ∧ (∀ k, Z₃ k - z k = e*c₃ k) ∧
      ∀ i j k, D i j k =
        chart d e (A i) (x₁ i) (x₃ i) (y j) (z k) (b₁ j) (b₃ j) (c₁ k) (c₃ k) := by
  let A := fun i => D i j₀ k₀
  have hA (i : I) : x₁ i + x₂ i + d*x₃ i = (d*e)*A i := by
    simpa [A, hY₁, hy, hY₃, hZ₁, hz, hZ₃] using h i j₀ k₀
  have hY (i : I) (j : J) :
      x₁ i*(Y₁ j-y j) + x₃ i*(d*(Y₃ j-y j)) = (d*e)*(D i j k₀ - A i*y j) := by
    have row := h i j k₀
    simp only [hZ₁, hz, hZ₃, mul_one] at row
    linear_combination row - y j * hA i
  have hZ (i : I) (k : K) :
      x₁ i*(Z₁ k-z k) + x₃ i*(d*(Z₃ k-z k)) = (d*e)*(D i j₀ k - A i*z k) := by
    have row := h i j₀ k
    simp only [hY₁, hy, hY₃, mul_one] at row
    linear_combination row - z k * hA i
  obtain ⟨b₁, b₃, hb₁, hb₃⟩ := two_rates x₁ x₃ p q u d e hd hu _ _ _ hY
  obtain ⟨c₁, c₃, hc₁, hc₃⟩ := two_rates x₁ x₃ p q u d e hd hu _ _ _ hZ
  refine ⟨A, b₁, b₃, c₁, c₃, hA, hb₁, hb₃, hc₁, hc₃, ?_⟩
  intro i j k
  apply mul_left_cancel₀ (mul_ne_zero hd he)
  rw [← h]
  have hy₁ : Y₁ j = y j + (d*e)*b₁ j := by linear_combination hb₁ j
  have hy₃ : Y₃ j = y j + e*b₃ j := by linear_combination hb₃ j
  have hz₁ : Z₁ k = z k + (d*e)*c₁ k := by linear_combination hc₁ k
  have hz₃ : Z₃ k = z k + e*c₃ k := by linear_combination hc₃ k
  rw [hy₁, hy₃, hz₁, hz₃]
  unfold chart
  linear_combination (y j*z k) * hA i

/-- The residue is a restriction of multiplication in the same square-zero
algebra as for three equal poles. Killing the smaller scale e already kills
both quadratic cross terms. -/
theorem residue_square_zero {F : Type*} [CommRing F] (φ : S →+* F)
    (d e : S) (he : φ e = 0) (A x₁ x₃ y z b₁ b₃ c₁ c₃ : S) :
    φ (chart d e A x₁ x₃ y z b₁ b₃ c₁ c₃) =
      DyadicTriple.pairing (φ A) (φ x₁) (φ x₃)
        (DyadicTriple.coords (φ y) (φ b₁) (φ b₃) *
         DyadicTriple.coords (φ z) (φ c₁) (φ c₃)) := by
  change φ (chart d e A x₁ x₃ y z b₁ b₃ c₁ c₃) =
    φ A * (φ y * φ z) + φ x₁ * (φ y * φ c₁ + φ b₁ * φ z) +
    φ x₃ * (φ y * φ c₃ + φ b₃ * φ z)
  simp only [chart, map_add, map_mul, he, mul_zero, zero_mul, add_zero]
  ring

#print axioms two_rates
#print axioms normalized_unequal
#print axioms residue_square_zero
end ThreePoleUnequal
