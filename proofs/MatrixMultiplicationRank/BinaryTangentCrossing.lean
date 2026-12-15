import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Consider a rank-two tangent packet over the binary field with three ordinary
crossings and a common restricted last factor. On a suitable first-axis
point quotient the projected packet can
be written using at most two products, including its noncrossing tangent
product. The physical rectangle and its external rank lower bound enter
only in the written application. -/

namespace BinaryTangentCrossing

abbrev Plane := Fin 2 → ZMod 2

/-- Ordinary crossings surviving after killing the point `r`. -/
def survivors (directions : Fin 3 → Plane) (r : Plane) : Finset (Fin 3) :=
  Finset.univ.filter fun i => directions i ≠ r

/-- The full cost includes the noncrossing tangent product. -/
def cost (directions : Fin 3 → Plane) (base r : Plane) : Nat :=
  (survivors directions r).card + if base = r then 0 else 1

/-- Four marked nonzero directions in a binary plane admit a point
quotient on which at most two survive, counted with multiplicity. -/
theorem choose_point : ∀ (directions : Fin 3 → Plane) (base : Plane),
    (∀ i, directions i ≠ 0) → base ≠ 0 →
    ∃ r : Plane, r ≠ 0 ∧ cost directions base r ≤ 2 := by
  have finiteWitness : ∀ (directions : Fin 3 → Plane) (base : Plane),
      (∀ i, directions i ≠ 0) → base ≠ 0 →
      (cost directions base base ≤ 2 ∨ ∃ i, cost directions base (directions i) ≤ 2) := by
    decide +kernel
  intro directions base h hb
  rcases finiteWitness directions base h hb with hbase | ⟨i, hi⟩
  · exact ⟨base, hb, hbase⟩
  · exact ⟨directions i, h i, hi⟩

/-- Off the base point, one of the two allowed transverse tangent
directions is exactly the point being killed. -/
theorem gauge_direction : ∀ (base transverse r : Plane), base ≠ 0 →
    transverse ≠ 0 → base ≠ transverse → r ≠ 0 →
    r = base ∨ r = transverse ∨ r = transverse + base := by decide +kernel

variable {K V W X : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- Given the vanishing off-diagonal equation, absorb the sole surviving
tangent crossing into the three ordinary pair matrices at a point quotient.
The argument applies to the tensor product bilinear map. -/
theorem absorb (B : V →ₗ[K] W →ₗ[K] X) (p : Fin 3 → V) (x : Fin 3 → W)
    (w : V) (y : W) (off : w + ∑ i, p i = 0) :
    B w y + ∑ i, B (p i) (x i) = ∑ i, B (p i) (x i - y) := by
  have fixedEnd : B (∑ i, p i) y = ∑ i, B (p i) y := by
    change B.flip y (∑ i, p i) = ∑ i, B.flip y (p i)
    exact map_sum _ _ _
  rw [eq_neg_of_add_eq_zero_left off]
  simp only [map_neg, LinearMap.neg_apply, fixedEnd, map_sub, Finset.sum_sub_distrib]
  abel

/-- In a gauge where exactly one tangent crossing survives each point
quotient, four marked directions and the off-diagonal relation give an
explicit two-product upper bound. There may be up to eleven further
large-diagonal products outside this packet. -/
theorem packet_compression (B : V →ₗ[K] W →ₗ[K] X)
    (directions : Fin 3 → Plane) (base : Plane)
    (nonzero : ∀ i, directions i ≠ 0) (baseNonzero : base ≠ 0)
    (p : Plane → Fin 3 → V) (x : Plane → Fin 3 → W)
    (w pBase : Plane → V) (y xBase : Plane → W)
    (kills : ∀ r i, directions i = r → p r i = 0)
    (killsBase : ∀ r, base = r → pBase r = 0)
    (off : ∀ r, r ≠ 0 → w r + ∑ i, p r i = 0) :
    ∃ r : Plane, r ≠ 0 ∧ cost directions base r ≤ 2 ∧
      B (w r) (y r) + (∑ i, B (p r i) (x r i)) + B (pBase r) (xBase r) =
      (∑ i ∈ survivors directions r, B (p r i) (x r i - y r)) +
        (if base = r then 0 else B (pBase r) (xBase r)) := by
  obtain ⟨r, hr, hcost⟩ := choose_point directions base nonzero baseNonzero
  refine ⟨r, hr, hcost, ?_⟩
  rw [absorb B (p r) (x r) (w r) (y r) (off r hr)]
  congr 1
  · unfold survivors
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : directions i = r
    · simp [h, kills r i h]
    · simp [h]
  · by_cases h : base = r
    · simp [h, killsBase r h]
    · simp [h]

#print axioms choose_point
#print axioms gauge_direction
#print axioms absorb
#print axioms packet_compression

end BinaryTangentCrossing
