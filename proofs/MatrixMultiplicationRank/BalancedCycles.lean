import proofs.MatrixMultiplicationRank.IsotopyObstructions
import Mathlib.Algebra.Module.Submodule.Map

/-! Algebraic steps in the balanced mixed-cycle criterion for dyadic reduction. -/
namespace MatrixRank.BalancedCycles

open MatrixProductIsotopy

section Word
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
abbrev M := Matrix n n R

/-- Independent vertex bases cancel along every closed mixed word. -/
theorem word_change (P Q U : (M (n := n) (R := R))ˣ) {ι : Type*}
    (A B C : ι → M (n := n) (R := R)) (w : List (ι × ι × ι)) :
    (w.map (fun p => change P Q (A p.1) * change Q U (B p.2.1) * change U P (C p.2.2))).prod =
      change P P ((w.map (fun p => A p.1 * B p.2.1 * C p.2.2)).prod) := by
  induction w with
  | nil => simp [change]
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih, cycle_change]
    simp only [change, mul_assoc, Units.inv_mul_cancel_left]

theorem word_charpoly_change (P Q U : (M (n := n) (R := R))ˣ) {ι : Type*}
    (A B C : ι → M (n := n) (R := R)) (w : List (ι × ι × ι)) :
    ((w.map (fun p => change P Q (A p.1) * change Q U (B p.2.1) *
      change U P (C p.2.2))).prod).charpoly =
      ((w.map (fun p => A p.1 * B p.2.1 * C p.2.2)).prod).charpoly := by
  rw [word_change]
  apply conjugate_charpoly

end Word

section Lattice
variable {O X Y Z I : Type*} [CommRing O]
  [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y] [AddCommGroup Z] [Module O Z]

/-- A stable submodule for all cycles at X extends to an arrow-stable triple. -/
theorem propagate (A : I → Y →ₗ[O] X) (B : I → Z →ₗ[O] Y) (C : I → X →ₗ[O] Z)
    (LX : Submodule O X)
    (h : ∀ i j k, ((LX.map (C k)).map (B j)).map (A i) ≤ LX) :
    ∃ (LY : Submodule O Y) (LZ : Submodule O Z),
      (∀ i, LY.map (A i) ≤ LX) ∧ (∀ j, LZ.map (B j) ≤ LY) ∧ (∀ k, LX.map (C k) ≤ LZ) := by
  let LZ := ⨆ k, LX.map (C k)
  let LY := ⨆ j, LZ.map (B j)
  refine ⟨LY, LZ, ?_, fun j => le_iSup (fun t => LZ.map (B t)) j,
    fun k => le_iSup (fun t => LX.map (C t)) k⟩
  intro i
  dsimp only [LY, LZ]
  simp only [Submodule.map_iSup, iSup_le_iff]
  exact h i

end Lattice

section Alternative
variable {J I : Type*} [Fintype J] [Fintype I]

/-- A balanced nonnegative multiplier with negative total cost certifies infeasibility.
Both term-rescaling blocks may be combined into the finite type I. -/
theorem balanced_cost (w : J → I → ℚ) (c m : J → ℚ) (x : I → ℚ)
    (hm : ∀ j, 0 ≤ m j) (hb : ∀ i, ∑ j, m j * w j i = 0)
    (hf : ∀ j, 0 ≤ c j + ∑ i, w j i * x i) : 0 ≤ ∑ j, m j * c j := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mul_nonneg (hm j) (hf j))
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc] at h
  have hz : (∑ j, ∑ i, m j * w j i * x i) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hb, zero_mul, Finset.sum_const_zero]
  simpa only [hz, add_zero] using h

end Alternative

#print axioms word_charpoly_change
#print axioms propagate
#print axioms balanced_cost
end MatrixRank.BalancedCycles
