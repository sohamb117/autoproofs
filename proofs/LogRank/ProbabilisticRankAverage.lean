import proofs.LogRank.HammingRigidityCorners

/-! Averaging a pointwise error guarantee over any prescribed rectangle
selects one approximant with the same Hamming-error density there. -/

namespace LogRank.ProbabilisticRankAverage

open Finset Matrix RankCutProtocol HammingRigidityCorners

variable {X Y J K : Type*} [Fintype J] [Nonempty J] [Field K] [DecidableEq K]

omit [Field K] in
/-- The selected index may depend on the rectangle. The pointwise family of
approximants and the error budget are fixed globally. -/
theorem select_section (M : Matrix X Y K) (B : J → Matrix X Y K) (a d : ℕ)
    (entrywise : ∀ x y,d*(univ.filter (fun j ↦ M x y≠B j x y)).card ≤ a*Fintype.card J)
    (P : Finset X) (Q : Finset Y) :
    ∃ j : J,d*edits (sectionMatrix M P Q) (sectionMatrix (B j) P Q) ≤ a*(P.card*Q.card) := by
  classical
  let wrong (j : J) (x : P) (y : Q) : ℕ := if M x.val y.val≠B j x.val y.val then 1 else 0
  let dist (j : J) := edits (sectionMatrix M P Q) (sectionMatrix (B j) P Q)
  have dist_sum (j : J) : dist j = ∑ x,∑ y,wrong j x y := by
    simp only [dist,edits,sectionMatrix,Matrix.submatrix_apply,wrong,sum_boole,Nat.cast_id]
  have per (x : P) (y : Q) : d*(∑ j,wrong j x y) ≤ a*Fintype.card J := by
    simpa only [wrong,sum_boole,Nat.cast_id] using entrywise x.val y.val
  have total : d*(∑ j,dist j) ≤ (a*(P.card*Q.card))*Fintype.card J := calc
    _ = d*(∑ j,∑ x,∑ y,wrong j x y) := by simp only [dist_sum]
    _ = d*(∑ x,∑ j,∑ y,wrong j x y) := congrArg (d*·) sum_comm
    _ = d*(∑ x,∑ y,∑ j,wrong j x y) := congrArg (d*·) (sum_congr rfl (fun _ _ ↦ sum_comm))
    _ = ∑ x,∑ y,d*(∑ j,wrong j x y) := by simp only [Finset.mul_sum]
    _ ≤ ∑ _x : P,∑ _y : Q,a*Fintype.card J := sum_le_sum (fun x _ ↦ sum_le_sum (fun y _ ↦ per x y))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]; ring
  obtain ⟨j,_,best⟩ := univ.exists_min_image dist univ_nonempty
  refine ⟨j,Nat.le_of_mul_le_mul_right (c:=Fintype.card J) ?_ Fintype.card_pos⟩
  calc
    d*dist j*Fintype.card J = d*∑ _l : J,dist j := by simp; ring
    _ ≤ d*∑ l,dist l := Nat.mul_le_mul_left _ (sum_le_sum best)
    _ ≤ _ := total

/-- Restricting the selected global approximant also preserves its rank
bound. This supplies both local hypotheses for the rigidity criterion. -/
theorem select_rank [Fintype X] [Fintype Y] (M : Matrix X Y K) (B : J → Matrix X Y K) (a d t : ℕ)
    (entrywise : ∀ x y,d*(univ.filter (fun j ↦ M x y≠B j x y)).card ≤ a*Fintype.card J)
    (rankBound : ∀ j,(B j).rank≤t) (P : Finset X) (Q : Finset Y) :
    ∃ j : J,(sectionMatrix (B j) P Q).rank≤t ∧
      d*edits (sectionMatrix M P Q) (sectionMatrix (B j) P Q) ≤ a*(P.card*Q.card) := by
  obtain ⟨j,density⟩ := select_section M B a d entrywise P Q
  exact ⟨j,(IntegerRankReduction.submatrix_le (B j) (Subtype.val : P → X) (Subtype.val : Q → Y)).trans (rankBound j),density⟩

end LogRank.ProbabilisticRankAverage
