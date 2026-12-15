import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace DyadicPair

variable {R : Type*} [CommRing R]
variable {I J K : Type*}

/-- The polynomial divided difference of two decomposable tensors. -/
def chart (d x y z a b c : R) : R :=
  a*y*z + x*b*z + x*y*c + d*(a*b*z + a*y*c + x*b*c) + d^2*a*b*c

theorem chart_mul (d x y z a b c : R) :
    d * chart d x y z a b c = (x+d*a)*(y+d*b)*(z+d*c) - x*y*z := by
  unfold chart
  ring

/-- Normalizing two pivot coordinates lets us recover all three factor differences
    from the tensor difference over the original coefficient ring. -/
theorem factors_of_integral_difference
    (d : R) (X x : I → R) (Y y : J → R) (Z z : K → R)
    (D : I → J → K → R) (i₀ : I) (j₀ : J) (k₀ : K) (u : R)
    (hX : X i₀ = 1) (hx : x i₀ = 1) (hY : Y j₀ = 1) (hy : y j₀ = 1)
    (hu : z k₀ * u = 1)
    (h : ∀ i j k, X i*Y j*Z k - x i*y j*z k = d*D i j k) :
    ∃ (a : I → R) (b : J → R) (c : K → R),
      (∀ i, X i = x i+d*a i) ∧ (∀ j, Y j = y j+d*b j) ∧
      (∀ k, Z k = z k+d*c k) := by
  let c := D i₀ j₀
  have stepZ (k : K) : Z k - z k = d*c k := by
    simpa [c,hX,hx,hY,hy] using h i₀ j₀ k
  refine ⟨fun i => (D i j₀ k₀ - X i*c k₀)*u,
          fun j => (D i₀ j k₀ - Y j*c k₀)*u, c, ?_, ?_, ?_⟩
  · intro i
    have h₁ : X i*Z k₀ - x i*z k₀ = d*D i j₀ k₀ := by
      simpa [hY,hy] using h i j₀ k₀
    linear_combination u * h₁ - (X i*u) * stepZ k₀ - (X i-x i) * hu
  · intro j
    have h₁ : Y j*Z k₀ - y j*z k₀ = d*D i₀ j k₀ := by
      simpa [hX,hx] using h i₀ j k₀
    linear_combination u * h₁ - (Y j*u) * stepZ k₀ - (Y j-y j) * hu
  · intro k
    linear_combination stepZ k

theorem chart_of_normalized_pair [IsDomain R]
    (d : R) (hd : d ≠ 0) (X x : I → R) (Y y : J → R) (Z z : K → R)
    (D : I → J → K → R) (i₀ : I) (j₀ : J) (k₀ : K) (u : R)
    (hX : X i₀ = 1) (hx : x i₀ = 1) (hY : Y j₀ = 1) (hy : y j₀ = 1)
    (hu : z k₀ * u = 1)
    (h : ∀ i j k, X i*Y j*Z k - x i*y j*z k = d*D i j k) :
    ∃ (a : I → R) (b : J → R) (c : K → R), ∀ i j k,
      D i j k = chart d (x i) (y j) (z k) (a i) (b j) (c k) := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := factors_of_integral_difference d X x Y y Z z D i₀ j₀ k₀ u hX hx hY hy hu h
  refine ⟨a,b,c,fun i j k => ?_⟩
  apply mul_left_cancel₀ hd
  rw [chart_mul, ← ha, ← hb, ← hc]
  exact (h i j k).symm

variable {F : Type*} [CommRing F]

theorem residue_chart (φ : R →+* F) (d : R) (hd : φ d = 0)
    (x y z a b c : R) :
    φ (chart d x y z a b c) = φ a * φ y * φ z + φ x * φ b * φ z + φ x * φ y * φ c := by
  simp [chart,hd]

def twoProducts (D : I → J → K → F) : Prop :=
  ∃ (p s : I → F) (q t : J → F) (r u : K → F), ∀ i j k,
    D i j k = p i*q j*r k + s i*t j*u k

/-- A genuine three-product residue forces a transverse direction in every factor. -/
theorem all_transverse (x a : I → F) (y b : J → F) (z c : K → F)
    (h : ¬twoProducts (fun i j k => a i*y j*z k + x i*b j*z k + x i*y j*c k)) :
    (¬∃ lx : F, ∀ i, a i = lx*x i) ∧
    (¬∃ ly : F, ∀ j, b j = ly*y j) ∧
    (¬∃ lz : F, ∀ k, c k = lz*z k) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨l,hl⟩
    apply h
    refine ⟨x,x,fun j => l*y j+b j,y,z,c,?_⟩
    intro i j k
    dsimp only
    rw [hl]
    ring
  · rintro ⟨l,hl⟩
    apply h
    refine ⟨fun i => a i+l*x i,x,y,y,z,c,?_⟩
    intro i j k
    dsimp only
    rw [hl]
    ring
  · rintro ⟨l,hl⟩
    apply h
    refine ⟨a,x,y,fun j => b j+l*y j,z,z,?_⟩
    intro i j k
    dsimp only
    rw [hl]
    ring

#print axioms factors_of_integral_difference
#print axioms chart_of_normalized_pair
#print axioms residue_chart
#print axioms all_transverse
end DyadicPair
