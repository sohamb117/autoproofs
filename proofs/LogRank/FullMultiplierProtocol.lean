import proofs.LogRank.FullMultiplierRank
import proofs.LogRank.RankAdditiveProtocol

/-! A full two-valued column symmetry separates row spans. Either
party may use a different symmetry at each restriction, and the rank
split may be arbitrarily unbalanced. -/

namespace LogRank.FullMultiplierProtocol

open Finset Matrix RankCutProtocol MultiplicativeFoldProtocol RankAdditiveProtocol UniversalCompletion

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

/-- Public certificates use a two-valued query with both answers
present and an actual partner for every column of the current table. -/
def Symmetry (M : Matrix X Y K) : Prop :=
  ∃ (tag : X→Bool) (v : Bool→K) (partner : Y→Y),v false≠v true ∧
    (∀ b,∃ x,tag x=b) ∧ ∀ x y,M x (partner y)=v (tag x)*M x y

omit [Fintype X] [Fintype Y] in
theorem additive (A : Matrix X Y ℝ) (P : Finset X) (Q : Finset Y)
    (nz : ∀ x y,A x y≠0) (positive : 0<(sectionMatrix A P Q).rank)
    (symmetry : Symmetry (sectionMatrix A P Q)) : Additive A P Q := by
  classical
  let M := sectionMatrix A P Q
  obtain ⟨t,v,e,different,both,relation⟩ := symmetry
  let tag (x:X) := if h:x∈P then t ⟨x,h⟩ else false
  let S (b:Bool) := MultiplicativeFoldProtocol.side P tag b
  let f (b:Bool) (x:S b) : P := ⟨x.val,(mem_filter.mp x.property).1⟩
  have constant (b:Bool) (x:S b) : t (f b x)=b := by
    have eqn := (mem_filter.mp x.property).2
    simpa only [tag,dif_pos (mem_filter.mp x.property).1,f] using eqn
  have col : 0<Fintype.card Q := positive.trans_le M.rank_le_card_width
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp col
  refine ⟨tag,?_,?_⟩
  · intro b
    obtain ⟨x,hx⟩ := both b
    have mem : x.val∈S b := mem_filter.mpr ⟨x.property,by simpa only [tag,dif_pos x.property] using hx⟩
    exact FullMultiplierRank.positive_of_entry M (f b) (⟨x.val,mem⟩ : S b) y (nz x.val y.val)
  · exact FullMultiplierRank.rank_sum_le M t v e relation different (f false) (f true) (constant false) (constant true)

/-- Nonconstant full symmetries on either side give logarithmic
communication, without a hypothesis about the relative sizes or
ranks of their two fibers. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (d c : ℕ)
    (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),0<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ Symmetry (sectionMatrix (signMatrix M) P Q) ∨
        Symmetry (sectionMatrix (signMatrix M) P Q).transpose) :
    ∃ p : Protocol X Y,p.cost≤4*(d+c)+1 ∧ ∀ x y,p.eval x y=M x y := by
  apply RankAdditiveProtocol.protocol M binary d c top
  intro P Q positive
  have nz (x y) : signMatrix M x y≠0 := by
    change XorCoverProtocol.phase _≠0
    unfold XorCoverProtocol.phase
    split <;> norm_num
  rcases localData P Q positive with done|row|col
  · exact Or.inl done
  · exact Or.inr (Or.inl (additive _ P Q nz positive row))
  · refine Or.inr (Or.inr (additive (signMatrix M).transpose Q P (fun y x ↦ nz x y) ?_ col))
    change 0<(sectionMatrix (signMatrix M) P Q).transpose.rank
    simpa only [Matrix.rank_transpose] using positive

end LogRank.FullMultiplierProtocol
