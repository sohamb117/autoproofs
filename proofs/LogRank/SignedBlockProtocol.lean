import proofs.LogRank.SignedBlockIsolation
import proofs.LogRank.SignedCoverOutput

/-! Changing the output color by the baseline bit costs one message
from Bob. The remaining problem has a public disjoint one-cover. -/

namespace LogRank.SignedBlockProtocol

open UniversalCompletion SignedBlockIsolation SignedCoverOutput

variable {X Y I : Type*} [Fintype I]

theorem from_change (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (base : X)
    (A : I→X→Bool) (B : I→Y→Bool)
    (cover : ∀ x y,((SignedPivot.hits A B x y).card:ℤ)=change M base x y)
    (h : ℕ) (cap : Fintype.card I+1≤2^h) :
    ∃ p : Protocol X Y,p.cost≤h*(2*h+1)+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  have single (x y) : (SignedPivot.hits A B x y).card≤1 := by
    have e := cover x y
    unfold change at e
    split at e <;> omega
  obtain ⟨p,cost,ev⟩ := SignedCoverOutput.protocol A B single h cap
  refine ⟨.bob (fun y ↦ decide (M base y=1)) (recolor (1-·) p) p,?_,?_⟩
  · simpa only [Protocol.cost,recolor_cost,max_self] using Nat.succ_le_succ cost
  · intro x y
    rcases binary base y with b|b <;> rcases binary x y with a|a <;>
      simp only [Protocol.eval,recolor_eval,ev,cover,change,b,a] <;> norm_num

variable {T : I→Type*} [∀ i,Fintype (T i)]

theorem protocol (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y) (splices : Splices pat base)
    (h : ℕ) (labels : (∑ i,Fintype.card (T i))+1≤2^h) :
    ∃ p : Protocol X Y,p.cost≤h*(2*h+1)+1 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨A,B,cover⟩ := of_splicing M base pat H offset binary decomp splices
  exact from_change M binary base A B cover h (by simpa using labels)

end LogRank.SignedBlockProtocol
