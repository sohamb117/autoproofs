import proofs.MatrixMultiplicationRank.FiveMixedTerms
import proofs.MatrixMultiplicationRank.PartialDefect

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace FiveMixedTerms
open Matrix TensorDefect

private def bRows : Fin 7 → Fin 3 × Fin 5 := ![(1, 0), (0, 1), (2, 1), (2, 2), (1, 3), (2, 3), (1, 4)]
private def bCols : Fin 7 → Fin 3 × Fin 5 := ![(0, 0), (1, 0), (0, 1), (2, 1), (2, 2), (0, 3), (1, 4)]
private def bMinor : Matrix (Fin 7) (Fin 7) ℚ := !![0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 1, -1; 0, 0, 0, 0, 0, -1, 0; -1, 0, 0, 0, 0, 1, 0; 0, 0, -1, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0; 0, 0, -1, 0, -1, 0, 0]
private def bInverse : Matrix (Fin 7) (Fin 7) ℚ := !![0, 0, -1, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0; -1, 0, 0, 0, -1, 0, 0; -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 1, 0, -1; 0, 0, -1, 0, 0, 0, 0; 0, -1, -1, 0, 0, 0, 0]

theorem defect_b_lower : 7 ≤ (defect B C A).rank := by
  have lookup : ∀ i j : Fin 7,
      (if (bRows i).2 = (bCols j).2 then B (bRows i).2 (bRows i).1 (bCols j).1 else 0) -
      (B (bRows i).2 * (C (bCols j).2 * A (bRows i).2) * B (bCols j).2) (bRows i).1 (bCols j).1 =
      bMinor i j := by decide +kernel
  have minor : (defect B C A).submatrix bRows bCols = bMinor := by
    ext i j
    change defect B C A ((bRows i).1,(bRows i).2) ((bCols j).1,(bCols j).2) = _
    rw [defect_apply]
    exact lookup i j
  have inv : bInverse * bMinor = 1 := by decide +kernel
  have bound := Matrix.rank_mul_le_right bInverse bMinor
  rw [inv,Matrix.rank_one,Fintype.card_fin] at bound
  have dom := minor_rank_le (defect B C A) bRows bCols
  rw [minor] at dom
  exact bound.trans dom

private def cRows : Fin 8 → Fin 3 × Fin 5 := ![(0, 0), (0, 1), (1, 1), (0, 2), (2, 2), (0, 3), (2, 3), (0, 4)]
private def cCols : Fin 8 → Fin 3 × Fin 5 := ![(1, 1), (2, 1), (0, 2), (2, 2), (0, 3), (2, 3), (1, 4), (2, 4)]
private def cMinor : Matrix (Fin 8) (Fin 8) ℚ := !![0, 0, 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, -1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 1, 1, 0, 0, 0, 0, -1, -1; 0, 0, 0, 0, 0, 0, 1, 1; -1, 0, 0, 0, 0, 0, -1, 0; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, -1, -1, -1, 0, 0]
private def cInverse : Matrix (Fin 8) (Fin 8) ℚ := !![0, 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 1, 0, 1, 0; 0, -1, -1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, -1, 1, 0; 0, 0, 0, 0, 1, 1, -1, 0]

theorem defect_c_lower : 8 ≤ (defect C A B).rank := by
  have lookup : ∀ i j : Fin 8,
      (if (cRows i).2 = (cCols j).2 then C (cRows i).2 (cRows i).1 (cCols j).1 else 0) -
      (C (cRows i).2 * (A (cCols j).2 * B (cRows i).2) * C (cCols j).2) (cRows i).1 (cCols j).1 =
      cMinor i j := by decide +kernel
  have minor : (defect C A B).submatrix cRows cCols = cMinor := by
    ext i j
    change defect C A B ((cRows i).1,(cRows i).2) ((cCols j).1,(cCols j).2) = _
    rw [defect_apply]
    exact lookup i j
  have inv : cInverse * cMinor = 1 := by decide +kernel
  have bound := Matrix.rank_mul_le_right cInverse cMinor
  rw [inv,Matrix.rank_one,Fintype.card_fin] at bound
  have dom := minor_rank_le (defect C A B) cRows cCols
  rw [minor] at dom
  exact bound.trans dom

/-- Every exact completion pays a positive rank excess on all three axes. -/
theorem completion_budgets {J : Type*} [Fintype J] [DecidableEq J]
    (a b c : J → Mat) (h : Formula (Sum.elim A a) (Sum.elim B b) (Sum.elim C c)) :
    18 ≤ (∑ j, (a j).rank) ∧ 24 ≤ (∑ j, (b j).rank) ∧ 25 ≤ (∑ j, (c j).rank) := by
  let e : Fin 5 ↪ Fin 5 ⊕ J := ⟨Sum.inl, Sum.inl_injective⟩
  have h1 := defect_rank _ _ _ h
  have h2 := partial_defect_bound _ _ _ (cyclic _ _ _ h) e
  have h3 := partial_defect_bound _ _ _ (cyclic _ _ _ (cyclic _ _ _ h)) e
  have nb := defect_b_lower
  have nc := defect_c_lower
  change (defect B C A).rank + _ ≤ _ at h2
  change (defect C A B).rank + _ ≤ _ at h3
  have inconsistent := no_saturated_extension a b c h
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,rank_A,rank_B,rank_C,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h1 h2 h3 inconsistent
  have not17 : (∑ j, (a j).rank) ≠ 17 := by
    intro z
    apply inconsistent
    norm_num [z]
  omega

#print axioms completion_budgets
end FiveMixedTerms
