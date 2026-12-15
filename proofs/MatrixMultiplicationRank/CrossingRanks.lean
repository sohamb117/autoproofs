import proofs.MatrixMultiplicationRank.StructuralDefect

namespace CrossingRanks
open Matrix
variable {F : Type*} [Field F]

/-- If terms sharing a middle factor have zero off-diagonal sum, the ranks
needed for their two diagonal blocks fit within their original multiplicity. -/
theorem shared_direction {M A B C D : Type*} [Fintype M] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (a : Matrix A M F) (b : Matrix B M F)
    (c : Matrix M C F) (d : Matrix M D F) (off : b*c=0) :
    (a*c).rank + (b*d).rank ≤ Fintype.card M := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero off
  have l := Matrix.rank_mul_le_right a c
  have r := Matrix.rank_mul_le_left b d
  omega

/-- Apply both flattenings of a vanishing crossing sum. `pairBC` and `pairAB`
represent the columns (respectively rows) of the paired retained factors. -/
theorem pair_rank_budget {M A C U V : Type*} [Fintype M] [Fintype A] [Fintype C]
    [Fintype U] [Fintype V] (endA : Matrix A M F) (pairBC : Matrix M U F)
    (pairAB : Matrix V M F) (endC : Matrix M C F)
    (left : endA*pairBC=0) (right : pairAB*endC=0) :
    endA.rank + endC.rank + pairAB.rank + pairBC.rank ≤ 2*Fintype.card M := by
  have x := Matrix.rank_add_rank_le_card_of_mul_eq_zero left
  have y := Matrix.rank_add_rank_le_card_of_mul_eq_zero right
  omega

/-- Select basis pairs from one side of a tensor and absorb all coefficient changes
into the other side. Evaluation on any linear functional recovers the same tensor. -/
theorem refactor_pairs {T H V Y : Type*} [Fintype T] [Fintype H]
    [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
    (b : Basis H F V) (pairs : T → V) (ends : T → Y) (ev : V →ₗ[F] F) :
    ∑ t, ev (pairs t) • ends t =
      ∑ i, ev (b i) • (∑ t, (b.repr (pairs t) i) • ends t) := by
  classical
  have expand (t : T) : ev (pairs t) = ∑ i, b.repr (pairs t) i * ev (b i) := by
    conv_lhs => rw [← b.sum_repr (pairs t)]
    simp [smul_eq_mul]
  simp_rw [expand, Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm]

#print axioms refactor_pairs
#print axioms shared_direction
#print axioms pair_rank_budget
end CrossingRanks
