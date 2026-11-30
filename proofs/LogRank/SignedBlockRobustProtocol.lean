import proofs.LogRank.SignedBlockEnergy
import proofs.LogRank.BoundedWitnessProtocol

/-! Bounded unsigned variation in an integral additive block decomposition
gives an exact protocol. Parity recovers the signed change from its total
absolute size. The moment test uses at most a square-root number of
threshold labels per local row pattern. -/

namespace LogRank.SignedBlockRobustProtocol

open Finset UniversalCompletion SignedCoverOutput SignedPivot

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {T : I→Type*} [∀ i,Fintype (T i)]

omit [Fintype I] in
private theorem parity (s : Finset I) (d : I→ℤ) :
    ((∑ i∈s,(d i).natAbs : ℕ):ℤ)%2=(∑ i∈s,d i)%2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Nat.cast_add]
    have term : ((d i).natAbs:ℤ)%2=d i%2 := by
      rw [Int.natCast_natAbs]
      rcases le_total 0 (d i) with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; omega
    omega

private theorem decode {J : Type*} [Fintype J] (M : Matrix X Y ℤ) (base : X)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (d : X→Y→I→ℤ)
    (additive : ∀ x y,∑ i,d x y i=M x y-M base y)
    (A : J→X→Bool) (B : J→Y→Bool)
    (encoded : ∀ x y,(hits A B x y).card=∑ i,(d x y i).natAbs)
    (K l : ℕ) (labels : Fintype.card J≤2^l) (bound : ∀ x y,(hits A B x y).card≤K) :
    ∃ p : Protocol X Y,p.cost≤BoundedWitnessProtocol.bits K l+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  obtain ⟨p,cost,ev⟩ := BoundedWitnessProtocol.exact_count A B K l labels bound
  refine ⟨.bob (fun y ↦ decide (M base y=1)) (recolor (fun z ↦ 1-z%2) p)
    (recolor (fun z ↦ z%2) p),?_,?_⟩
  · simpa only [Protocol.cost,recolor_cost,max_self] using Nat.succ_le_succ cost
  · intro x y
    have eqn := parity univ (d x y)
    rw [additive] at eqn
    rcases binary base y with b|b <;> rcases binary x y with a|a <;>
      simp [Protocol.eval,recolor_eval,ev,encoded,b,a] at eqn ⊢ <;> omega

omit [Fintype X] [Fintype Y] [∀ i,Fintype (T i)] in
private theorem increments (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i)
    (H : ∀ i,T i→Y→ℤ) (offset : Y→ℤ) (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y) :
    ∀ x y,(∑ i,(H i (pat i x) y-H i (pat i base) y))=M x y-M base y := by
  intro x y
  rw [sum_sub_distrib,decomp,decomp]
  ring

/-- A label for each unit change of each alphabet symbol gives a
global deterministic protocol under a uniform total-variation bound. -/
theorem of_variation (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (K l : ℕ) (labels : (∑ i,Fintype.card (T i))*K≤2^l)
    (bound : ∀ x y,(∑ i,(H i (pat i x) y-H i (pat i base) y).natAbs)≤K) :
    ∃ p : Protocol X Y,p.cost≤BoundedWitnessProtocol.bits K l+1 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨A,B,e⟩ := SignedBlockThreshold.encode base pat H K bound
  exact decode M base binary _ (increments M base pat H offset decomp) A B e K l
    (by simpa using labels) (fun x y ↦ (e x y).trans_le (bound x y))

/-- An average centered square test on pairwise independent masks
alone implies a deterministic protocol, allowing non-Boolean hybrids. -/
theorem of_moment {W : Type*} [Fintype W] [Nonempty W]
    (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (mask : X→W→I→Bool) (design : ∀ x,SignedBlockMasks.Design (mask x))
    (K l : ℕ) (labels : (∑ i,Fintype.card (T i))*Nat.sqrt K≤2^l)
    (bound : ∀ x y,∑ z,(2*(M base y+∑ i,if mask x z i then H i (pat i x) y-H i (pat i base) y else 0)-1)^2
      ≤ (Fintype.card W:ℤ)*K) :
    ∃ p : Protocol X Y,p.cost≤BoundedWitnessProtocol.bits K l+1 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨A,B,e⟩ := SignedBlockEnergy.encoded_sqrt base pat H (M base) mask design K bound
  exact decode M base binary _ (increments M base pat H offset decomp) A B (fun x y ↦ (e x y).1) K l
    (by simpa using labels) (fun x y ↦ (e x y).2)

end LogRank.SignedBlockRobustProtocol
