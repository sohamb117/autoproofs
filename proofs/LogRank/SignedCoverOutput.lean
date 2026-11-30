import proofs.LogRank.UnambiguousCoverProtocol
import proofs.LogRank.SignedPivot

/-! Boolean feature masks and output relabeling for disjoint-cover
protocols of signed Boolean matrices. -/

namespace LogRank.SignedCoverOutput

open Finset UniversalCompletion

variable {X Y I : Type*}

def recolor (color : ℤ → ℤ) : Protocol X Y → Protocol X Y
  | .leaf v => .leaf (color v)
  | .alice q l r => .alice q (recolor color l) (recolor color r)
  | .bob q l r => .bob q (recolor color l) (recolor color r)

theorem recolor_cost (color : ℤ → ℤ) (p : Protocol X Y) :
    (recolor color p).cost=p.cost := by induction p <;> simp [recolor,Protocol.cost, *]

theorem recolor_eval (color : ℤ → ℤ) (p : Protocol X Y) (x : X) (y : Y) :
    (recolor color p).eval x y=color (p.eval x y) := by
  induction p <;> simp [recolor,Protocol.eval, *] <;> split <;> rfl

/-- The Boolean masks of an unambiguous one-cover give an exact
public-output protocol for the cardinality of the intersection. -/
theorem protocol [Fintype I] (A : I→X→Bool) (B : I→Y→Bool)
    (single : ∀ x y,(SignedPivot.hits A B x y).card≤1) (h : ℕ) (cap : Fintype.card I+1≤2^h) :
    ∃ p : Protocol X Y,p.cost≤h*(2*h+1) ∧ ∀ x y,p.eval x y=((SignedPivot.hits A B x y).card:ℤ) := by
  classical
  let U (x : X) := univ.filter (fun i ↦ A i x=true)
  let V (y : Y) := univ.filter (fun i ↦ B i y=true)
  have sets (x y) : U x∩V y=SignedPivot.hits A B x y := by ext i; simp [U,V,SignedPivot.hits]
  obtain ⟨p,cost,ev⟩ := UnambiguousCoverProtocol.protocol U V (fun x y ↦ (sets x y).symm ▸ single x y) h cap
  exact ⟨p,cost,fun x y ↦ (ev x y).trans (by rw [sets])⟩

end LogRank.SignedCoverOutput
