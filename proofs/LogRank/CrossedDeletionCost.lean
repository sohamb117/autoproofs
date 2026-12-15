import proofs.LogRank.CrossedDeletionBarrier
import proofs.LogRank.CrossedExactProtocol

/-! The exact cost of crossed lookup cannot drop even one bit when fewer
than 2^(n−1) arbitrary full row profiles and as many columns are removed. -/

namespace LogRank.CrossedDeletionCost

open Matrix Finset UniversalCompletion CrossedCubeProtocol
open CrossedDeletionBarrier (Rows Cols)
open CrossedDistance (binaryMatrix complementBit)
open CrossedExactProtocol (colour)

noncomputable section

theorem binary_rank (n : ℕ) (hn : 0<n) : (binaryMatrix n).rank=n^2+1 := by
  have eqn : colour (Fin n) 1=bit (Fin n) := by
    ext x y
    rcases binary (Fin n) x y with h|h <;> simp [colour,h]
  simpa only [eqn,binaryMatrix] using CrossedExactProtocol.real_rank n hn 1 (Or.inr rfl)

/-- Both output-indicator ranks remain n²+1 under the indicated
simultaneous row and column deletions. -/
theorem colours (n : ℕ) (hn : 0<n) (P : Finset (Rows n)) (Q : Finset (Cols n))
    (fp : (univ \ P).card<2^(n-1)) (fq : (univ \ Q).card<2^(n-1)) :
    let M := (bit (Fin n)).submatrix (Subtype.val : P→_) (Subtype.val : Q→_)
    (M.map (Int.castRingHom ℝ)).rank=n^2+1 ∧
      ((ZeroBorderRank.complement M).map (Int.castRingHom ℝ)).rank=n^2+1 := by
  have yes := CrossedDeletionBarrier.binary_stability (binaryMatrix n) P Q _
    (CrossedDistance.ordinary n) fp fq
  have no := CrossedDeletionBarrier.binary_stability ((complementBit n).map (Int.castRingHom ℝ)) P Q _
    (CrossedDistance.complement n) fp fq
  exact ⟨yes.trans (binary_rank n hn),no.trans ((CrossedDistance.complement_rank n).trans (binary_rank n hn))⟩

/-- For a power of two addresses the restricted table retains exactly
the original public-output deterministic communication cost. -/
theorem optimal (d : ℕ) (P : Finset (Rows (2^d))) (Q : Finset (Cols (2^d)))
    (fp : (univ \ P).card<2^(2^d-1)) (fq : (univ \ Q).card<2^(2^d-1)) :
    let M := (bit (Fin (2^d))).submatrix (Subtype.val : P→_) (Subtype.val : Q→_)
    (∃ p : Protocol P Q,p.cost=2*d+2 ∧ ∀ x y,p.eval x y=M x y) ∧
      ∀ p : Protocol P Q,(∀ x y,p.eval x y=M x y) → 2*d+2≤p.cost := by
  classical
  let M := (bit (Fin (2^d))).submatrix (Subtype.val : P→_) (Subtype.val : Q→_)
  obtain ⟨first,second⟩ := colours (2^d) (by positivity) P Q fp fq
  obtain ⟨⟨p,cost,ok⟩,_⟩ := CrossedExactProtocol.optimal d
  have low := CrossedExactProtocol.lower_of_equal_ranks M (fun x y ↦ binary _ x.val y.val) d first second
  exact ⟨⟨p.restrict Subtype.val Subtype.val,(Protocol.cost_restrict ..).trans cost,
    fun x y ↦ (Protocol.eval_restrict ..).trans (ok x.val y.val)⟩,low⟩

end
end LogRank.CrossedDeletionCost
