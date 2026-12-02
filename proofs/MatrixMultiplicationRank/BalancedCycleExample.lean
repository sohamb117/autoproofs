import proofs.MatrixMultiplicationRank.BalancedCycles

/-! Perminov scheme d2a1f0825fc760b6cce20909a8b293c0997250d4.
The table stores twice each term weight. Indexing is zero-based. -/
namespace MatrixRank.BalancedCycleExample

open Matrix Polynomial MatrixProductIsotopy.Corpus

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
abbrev M3 := Matrix (Fin 3) (Fin 3) ℚ

def terms : List Term := [
  ⟨2, #[0, 1, 0, 0, 0, 0, 0, -1, 0], #[0, 0, 0, -1, 0, 0, -1, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, -1, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, -1, 0]⟩,
  ⟨1, #[2, 0, 2, 1, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, -1, 0, -1], #[0, 0, 0, 0, 0, 0, -1, 0, 0]⟩,
  ⟨2, #[0, 1, -1, 0, 0, 0, 0, -1, 1], #[0, 0, 0, 0, 0, 0, -1, 0, 0], #[1, 0, 0, 0, 0, 0, -1, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 0, 0, 1, 0, 1], #[0, 0, 0, 0, 0, 0, 0, -1, 0], #[0, 0, 0, 0, 0, -1, 0, 0, 1]⟩,
  ⟨2, #[2, 0, 0, 1, 0, 0, 0, 0, 0], #[-1, 0, -1, 0, 0, 0, 1, 0, 1], #[0, -1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 0, 0, 0, 1, -1], #[0, 0, 0, 0, 0, 1, 0, 0, 0], #[-1, 0, -1, 0, 0, 0, 1, 0, 1]⟩,
  ⟨2, #[0, 0, 0, 1, 0, 0, -1, 0, 0], #[0, 1, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨2, #[-1, 0, -1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, -1, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, -1, 0, 0, 1, 0], #[0, 0, 0, 0, -1, 0, 0, 0, 0], #[0, 0, 0, 0, 0, -1, 0, 0, 0]⟩,
  ⟨2, #[1, 0, 0, 0, 0, 0, -1, 0, 0], #[1, 0, 0, 0, 0, 0, 0, 0, 0], #[1, -2, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 2, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 0, -1, 0, -1, 0, 0, 0], #[0, -1, 0, 0, 1, 1, 0, 0, 0]⟩,
  ⟨1, #[0, 0, 0, -1, 0, -1, 0, 0, 0], #[0, 0, -1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, -2, 0, -1, 2, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 1, 0, 0, -1, 0, 0, -1], #[0, 1, 0, 0, 0, 0, 0, -1, -1]⟩,
  ⟨2, #[0, 0, 0, 0, 0, -1, 0, 0, 1], #[0, 0, 0, 0, 0, 1, 0, 1, 1], #[0, 0, 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨2, #[-1, -1, 0, 0, 0, 0, 0, 0, 0], #[1, -1, 0, 0, 0, 0, 0, 1, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 0, 0, -1, 0, 0], #[2, -1, 0, 1, 1, 1, 0, 1, 0], #[-1, 2, -1, -1, -1, -1, 0, 0, 0]⟩,
  ⟨1, #[0, -1, 0, 0, 0, 0, 0, 0, 0], #[-1, 1, 0, 1, -1, 1, 0, -1, 0], #[-1, 2, -1, 1, -2, -2, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, -1, 0, -1, 0, 0], #[0, 0, 0, 1, 1, 1, 0, 0, 0], #[0, 0, 0, 0, -1, -1, 0, 0, 0]⟩,
  ⟨1, #[2, 0, 0, 1, 0, 1, 0, 0, 0], #[0, 0, 1, 0, 0, 0, -1, 0, -1], #[0, -2, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 0, -1, -1, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 1, 0], #[0, 0, 0, 0, -1, 0, 0, 0, -1]⟩,
  ⟨2, #[0, 1, 0, 0, 0, 0, 0, -1, 1], #[0, 0, 0, 0, 0, 1, -1, 0, 0], #[-1, 0, -1, 0, 0, 0, 1, 0, 0]⟩,
  ⟨1, #[0, -1, 0, 0, 0, 0, 2, 0, 0], #[-1, 1, 0, -1, -1, -1, 0, -1, 0], #[1, -2, 1, 1, 2, 2, 0, 0, 0]⟩]

theorem all_729_integer : ∀ i j k : Fin 9,
    (terms.map (fun t => component t i j k)).sum = 2 * target i j k := by decide

theorem scheme_identity (i j k : Fin 9) :
    (terms.map (fun t => (component t i j k : ℚ)/2)).sum = (target i j k : ℚ) :=
  rational_formula terms i j k (all_729_integer i j k)

def A (i : Fin 23) : M3 := ((terms[i.val]!.twiceWeight : ℚ)/2) • matrix terms[i.val]!.a
def B (i : Fin 23) : M3 := matrix terms[i.val]!.b
def Cc (i : Fin 23) : M3 := matrix terms[i.val]!.c

def trace3 (M : M3) : ℚ := M 0 0 + M 1 1 + M 2 2

def principal2 (M : M3) : ℚ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 +
  M 1 1 * M 2 2 - M 1 2 * M 2 1

def det3 (M : M3) : ℚ :=
  M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 -
  M 0 2 * M 1 1 * M 2 0 - M 0 1 * M 1 0 * M 2 2 - M 0 0 * M 1 2 * M 2 1

theorem charpoly3 (M : M3) : M.charpoly =
    X^3 - C (trace3 M) * X^2 + C (principal2 M) * X - C (det3 M) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, trace3, principal2, det3]
  ring

def mm (P Q : M3) : M3 := fun i j => P i 0 * Q 0 j + P i 1 * Q 1 j + P i 2 * Q 2 j

theorem mul_eq_mm (P Q : M3) : P * Q = mm P Q := by
  ext i j
  simp [mm, Matrix.mul_apply, Fin.sum_univ_succ, add_assoc]

def cycle (i : Fin 23) : M3 := A i * B i * Cc i

theorem single_coefficients : ∀ i : Fin 23,
    trace3 (cycle i) = (if i.val < 19 then 1 else 2) ∧
    principal2 (cycle i) = (if i.val < 19 then 0 else 1) ∧ det3 (cycle i) = 0 := by
  simp only [cycle, mul_eq_mm]
  decide +kernel

/-- Every individual characteristic polynomial is one of two integral cubics. -/
theorem single_charpoly (i : Fin 23) : (cycle i).charpoly =
    (if i.val < 19 then X^3 - X^2 else X^3 - C 2 * X^2 + X) := by
  obtain ⟨ht, hp, hd⟩ := single_coefficients i
  rw [charpoly3, ht, hp, hd]
  split_ifs <;> simp

/-- The crossed two-term trace has a dyadic pole although all single polynomials are integral. -/
theorem mixed_trace : ((A 17 * B 17 * Cc 0) * (A 0 * B 0 * Cc 17)).trace = 1/2 := by
  have ht (M : M3) : M.trace = trace3 M := by
    simp [Matrix.trace, Matrix.diag, trace3, Fin.sum_univ_succ, add_assoc]
  simp only [ht, mul_eq_mm]
  decide +kernel

#print axioms scheme_identity
#print axioms single_charpoly
#print axioms mixed_trace
end MatrixRank.BalancedCycleExample
