import proofs.LogRank.SmallDoublingProtocol

/-! Alice may announce a cell before either party uses the small-doubling
protocol. Each cell may use a different side of its restricted matrix. -/

namespace LogRank.XorCoverProtocol

open Matrix LogRank.UniversalCompletion
open scoped Pointwise

abbrev Cell {X J : Type*} (tag : X → J) (j : J) := {x : X // tag x = j}

def cellMatrix {X Y J : Type*} (M : Matrix X Y ℤ) (tag : X → J) (j : J) :
    Matrix (Cell tag j) Y ℤ := M.submatrix Subtype.val id

/-- Announcing the cell adds at most d bits to the largest local protocol
depth. Only tags attained on an input require local protocols. -/
theorem announce_cells {X Y J : Type*} [Fintype J] (M : Matrix X Y ℤ) (tag : X → J)
    (d b : ℕ) (hJ : Fintype.card J ≤ 2^d)
    (localProtocols : ∀ j, Nonempty (Cell tag j) →
      ∃ p : Protocol (Cell tag j) Y, p.cost ≤ b ∧ ∀ x y, p.eval x y = cellMatrix M tag j x y) :
    ∃ p : Protocol X Y, p.cost ≤ d+b ∧ ∀ x y, p.eval x y = M x y := by
  classical
  have liftCell (j : J) : ∃ q : Protocol X Y, q.cost ≤ b ∧
      ∀ x, tag x = j → ∀ y, q.eval x y = M x y := by
    by_cases used : Nonempty (Cell tag j)
    · let pick (x : X) : Cell tag j := if eqn : tag x = j then ⟨x,eqn⟩ else Classical.choice used
      obtain ⟨p,hp,ep⟩ := localProtocols j used
      refine ⟨p.restrict pick id, by simpa only [Protocol.cost_restrict] using hp, ?_⟩
      intro x eqn y
      rw [Protocol.eval_restrict, ep]
      simp [cellMatrix, Matrix.submatrix, pick, eqn]
    · exact ⟨.leaf 0, Nat.zero_le _, fun x eqn _ ↦ (used ⟨⟨x,eqn⟩⟩).elim⟩
  choose part cost correct using liftCell
  obtain ⟨p,hp,ep⟩ := announce d b hJ tag part cost
  exact ⟨p,hp,fun x y ↦ (ep x y).trans (correct (tag x) x rfl y)⟩

/-- After Alice announces her tag, the local protocol may use the rows in
one cell and the columns in another. All local rank bounds are for the
conditioned matrices. -/
theorem adaptive_cell_protocol {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq J]
    (M : Matrix X Y ℤ) (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (tag : X → J)
    (d k l : ℕ) (hJ : Fintype.card J ≤ 2^d)
    (growth : ∀ j, Nonempty (Cell tag j) →
      let C := cellMatrix M tag j
      (rows C + rows C).card ≤ 2^k * (rows C).card ∨
      (rows C.transpose + rows C.transpose).card ≤ 2^k * (rows C.transpose).card)
    (rankBound : ∀ j, Nonempty (Cell tag j) →
      ((cellMatrix M tag j).map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : Protocol X Y, p.cost ≤ d+12*k+l+4 ∧ ∀ x y, p.eval x y = M x y := by
  obtain ⟨p,hp,ep⟩ := announce_cells M tag d (12*k+l+4) hJ (fun j h ↦
    either_side_protocol (cellMatrix M tag j) (fun x y ↦ hM x.val y) k l (growth j h) (rankBound j h))
  exact ⟨p, by omega, ep⟩

end LogRank.XorCoverProtocol
