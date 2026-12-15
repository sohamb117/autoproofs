import proofs.LogRank.HardCorePeeling
import proofs.LogRank.RankOverlapBudget
import proofs.LogRank.SignedRankTerminal

/-! A protocol can alternate additive one-bit cuts with removal of
cheap row and column slabs. A strict loss of one unit of mass in the
remaining core pays for both cheap terminal branches. -/

namespace LogRank.HybridMassProtocol

open Finset Matrix UniversalCompletion RankAdditiveProtocol
open MultiplicativeFoldProtocol (Solves side)

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Both public slabs have c-bit protocols and their joint complement
has strictly smaller positive mass. -/
abbrev Core (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (c : ℕ)
    (P : Finset X) (Q : Finset Y) :=
  HardCorePeeling.Cut M c P Q (fun H K ↦ μ H K < μ P Q)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem cheap_leaves (p : Protocol X Y) {c : ℕ} (cost : p.cost≤c) :
    ProtocolBalance.leaves p ≤ 2^c :=
  (ProtocolBalance.leaves_le_pow_cost p).trans (Nat.pow_le_pow_right (by decide) cost)

omit [Fintype X] [Fintype Y] in
/-- Graft a continuation onto the hard core, paying for one terminal
branch per discarded slab. -/
theorem peel (M : Matrix X Y ℤ) (P H : Finset X) (Q K : Finset Y) (c n : ℕ)
    (rows : Solves M (P \ H) Q c) (cols : Solves M P (Q \ K) c) (core : Small M H K n) :
    Small M P Q (n+2*2^c) := by
  classical
  obtain ⟨row,rcost,rok⟩ := rows
  obtain ⟨col,ccost,cok⟩ := cols
  obtain ⟨hard,leaves,hok⟩ := core
  let result : Protocol X Y := .alice (fun x ↦ decide (x∈H)) (.bob (fun y ↦ decide (y∈K)) hard col) row
  refine ⟨result,?_,?_⟩
  · have r := cheap_leaves row rcost
    have s := cheap_leaves col ccost
    change ProtocolBalance.leaves hard+ProtocolBalance.leaves col+ProtocolBalance.leaves row≤_
    omega
  · intro x hx y hy
    by_cases h:x∈H
    · by_cases k:y∈K
      · simpa only [result,Protocol.eval,decide_eq_true h,decide_eq_true k,ite_true] using hok x h y k
      · simpa only [result,Protocol.eval,decide_eq_true h,decide_eq_false k,Bool.false_eq_true,ite_true,ite_false]
          using cok x hx y (mem_sdiff.mpr ⟨hy,k⟩)
    · simpa only [result,Protocol.eval,decide_eq_false h,Bool.false_eq_true,ite_false]
        using rok x (mem_sdiff.mpr ⟨hx,h⟩) y hy

omit [Fintype X] [Fintype Y] in
/-- A mass unit covers two c-bit terminal protocols. Additive cuts
share the existing budget between their children. -/
theorem tree (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (c : ℕ)
    (positive : ∀ P Q,0<μ P Q)
    (localData : ∀ P Q,Solves M P Q c ∨ Core M μ c P Q ∨ RankMassProtocol.Row μ P Q ∨ RankMassProtocol.Col μ P Q) :
    ∀ P Q,Small M P Q (μ P Q*2^(c+1)) := by
  intro P Q
  generalize eqn : μ P Q=m
  induction m using Nat.strong_induction_on generalizing P Q with
  | h m ih =>
    rcases localData P Q with terminal | slab | row | col
    · obtain ⟨p,cost,ok⟩ := terminal
      have pos := positive P Q
      rw [eqn] at pos
      exact ⟨p,(cheap_leaves p cost).trans ((Nat.pow_le_pow_right (by decide) (Nat.le_succ c)).trans
        (Nat.le_mul_of_pos_left _ pos)),ok⟩
    · obtain ⟨H,_,K,_,rows,cols,strict⟩ := slab
      change μ H K < μ P Q at strict
      rw [eqn] at strict
      have sub := ih (μ H K) strict H K rfl
      obtain ⟨p,cap,ok⟩ := peel M P H Q K c _
        (SignedRankTerminal.ambient M _ _ c rows) (SignedRankTerminal.ambient M _ _ c cols) sub
      refine ⟨p,cap.trans ?_,ok⟩
      calc
        μ H K*2^(c+1)+2*2^c = (μ H K+1)*2^(c+1) := by rw [pow_succ]; ring
        _ ≤ m*2^(c+1) := Nat.mul_le_mul_right _ strict
    · obtain ⟨tag,sum⟩ := row
      let n (b : Bool) := μ (side P tag b) Q
      change n false+n true ≤ μ P Q at sum
      rw [eqn] at sum
      have down (b : Bool) : n b<m := by
        have lo : 0<n false := positive _ _
        have hi : 0<n true := positive _ _
        cases b <;> omega
      obtain ⟨p,cap,ok⟩ := row_join M P Q tag (fun b ↦ n b*2^(c+1)) (fun b ↦ ih _ (down b) _ _ rfl)
      exact ⟨p,cap.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ sum),ok⟩
    · obtain ⟨tag,sum⟩ := col
      let n (b : Bool) := μ P (side Q tag b)
      change n false+n true ≤ μ P Q at sum
      rw [eqn] at sum
      have down (b : Bool) : n b<m := by
        have lo : 0<n false := positive _ _
        have hi : 0<n true := positive _ _
        cases b <;> omega
      obtain ⟨p,cap,ok⟩ := col_join M P Q tag (fun b ↦ n b*2^(c+1)) (fun b ↦ ih _ (down b) _ _ rfl)
      exact ⟨p,cap.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ sum),ok⟩

/-- The two rules may alternate freely at different rectangular
restrictions of a single matrix. -/
theorem protocol (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (c d : ℕ)
    (positive : ∀ P Q,0<μ P Q)
    (localData : ∀ P Q,Solves M P Q c ∨ Core M μ c P Q ∨ RankMassProtocol.Row μ P Q ∨ RankMassProtocol.Col μ P Q)
    (top : μ univ univ≤2^d) :
    ∃ p : Protocol X Y,p.cost≤4*(d+c+1)+1 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,cap,ok⟩ := tree M μ c positive localData univ univ
  have bound : ProtocolBalance.leaves p ≤ 2^(d+c+1) := calc
    _ ≤ μ univ univ*2^(c+1) := cap
    _ ≤ 2^d*2^(c+1) := Nat.mul_le_mul_right _ top
    _ = _ := by rw [←pow_add, Nat.add_assoc]
  obtain ⟨q,depth,same⟩ := ProtocolBalance.balance p (d+c+1) bound
  exact ⟨q,depth,fun x y ↦ (same x y).trans (ok x (mem_univ _) y (mem_univ _))⟩

end
end LogRank.HybridMassProtocol
