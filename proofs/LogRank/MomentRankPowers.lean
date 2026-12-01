import proofs.LogRank.HigherSignMoments
import proofs.LogRank.DenseArbitraryPrimeWitness

/-! Product ranks are monotone under restriction and submultiplicative in
degree. Both estimates apply to arbitrary real matrices. -/

namespace LogRank.MomentRankPowers

open Matrix Finset Submodule HigherSignMoments
open scoped Kronecker

noncomputable section

variable {X Y U V : Type*} [Fintype X] [Fintype Y]

/-- Row restriction acts separately on each entry of a row tuple.
The two indexing maps can repeat or omit labels. -/
theorem restriction [Fintype U] [Fintype V] (S : Matrix X Y ℝ) (f : U → X) (g : V → Y) (d : ℕ) :
    (raw (S.submatrix f g) d).rank ≤ (raw S d).rank := by
  classical
  exact IntegerRankReduction.submatrix_le (raw S d) (fun w ↦ f ∘ w) g

/-- A product of degree a+b evaluates the tensor of degrees a and b on
the diagonal pair of columns. -/
theorem submultiplicative (S : Matrix X Y ℝ) (a b : ℕ) :
    (raw S (a+b)).rank ≤ (raw S a).rank*(raw S b).rank := by
  classical
  let split (w : Fin (a+b) → X) := (w ∘ Fin.castAdd b,w ∘ Fin.natAdd a)
  let diagCol (y : Y) := (y,y)
  let T := raw S a ⊗ₖ raw S b
  have equal : raw S (a+b) = T.submatrix split diagCol := by
    ext w y
    exact Fin.prod_univ_add (fun j ↦ S (w j) y)
  rw [equal,←DenseArbitraryPrimeWitness.rank_kronecker]
  exact IntegerRankReduction.submatrix_le T split diagCol

omit [Fintype X] in
/-- Degree one recovers the matrix up to row reindexing. -/
theorem degree_one (S : Matrix X Y ℝ) : (raw S 1).rank = S.rank := by
  classical
  let e : (Fin 1 → X) ≃ X :=
    { toFun := fun w ↦ w 0
      invFun := fun x _ ↦ x
      left_inv := fun w ↦ funext (fun i ↦ congrArg w (Subsingleton.elim 0 i))
      right_inv := fun _ ↦ rfl }
  have same : raw S 1 = S.submatrix e (Equiv.refl Y) := by
    ext w y
    exact Fin.prod_univ_one (fun j ↦ S (w j) y)
  rw [same,Matrix.rank_submatrix]

/-- The estimate includes degree zero and zero-dimensional input types.
In degree zero the table has exactly one row. -/
theorem power (S : Matrix X Y ℝ) (d : ℕ) : (raw S d).rank ≤ S.rank^d := by
  classical
  induction d with
  | zero =>
    simpa using (raw S 0).rank_le_card_height
  | succ d ih =>
    have step := submultiplicative S d 1
    rw [degree_one] at step
    exact step.trans ((Nat.mul_le_mul_right _ ih).trans_eq (pow_succ ..).symm)

/-- Any nonempty sign table has positive product rank in every degree,
since the tuple which repeats one row is everywhere nonzero. -/
theorem positive [Nonempty X] [Nonempty Y] (S : Matrix X Y ℝ)
    (signs : ∀ x y,(S x y)^2=1) (d : ℕ) : 0 < (raw S d).rank := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  let w : Fin d→X := fun _ ↦ x
  have value : (raw S d).row w y ≠ 0 := by
    change (∏ j : Fin d, S (w j) y) ≠ 0
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    intro h
    simpa [h] using signs (w j) y
  have nz : (raw S d).row w ≠ 0 := fun h ↦ value (congrFun h y)
  have one : span ℝ {(raw S d).row w} ≤ productSpace S d :=
    (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨w,rfl⟩)
  have dim := Submodule.finrank_mono one
  rw [finrank_span_singleton nz] at dim
  exact dim.trans_eq (raw S d).rank_eq_finrank_span_row.symm

end
end LogRank.MomentRankPowers
