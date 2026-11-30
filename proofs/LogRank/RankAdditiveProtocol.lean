import proofs.LogRank.MultiplicativeFoldProtocol
import proofs.LogRank.ProtocolBalance

/-! Rank-additive cuts need no balance in rank or in the input sizes.
Their protocol tree has at most rank-many terminal nodes; protocol
balancing controls its depth even when its original depth is large. -/

namespace LogRank.RankAdditiveProtocol

open Matrix Finset UniversalCompletion RankCutProtocol MultiplicativeFoldProtocol

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Every child in an additive cut has positive rank, so both have
strictly smaller rank and the recursion has a finite leaf budget. -/
def Additive (A : Matrix X Y ℝ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ tag : X→Bool,(∀ b,0<(sectionMatrix A (MultiplicativeFoldProtocol.side P tag b) Q).rank) ∧
    (sectionMatrix A (MultiplicativeFoldProtocol.side P tag false) Q).rank+
      (sectionMatrix A (MultiplicativeFoldProtocol.side P tag true) Q).rank≤(sectionMatrix A P Q).rank

def Small (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (n : ℕ) : Prop :=
  ∃ p : Protocol X Y,ProtocolBalance.leaves p≤n ∧ ∀ x∈P,∀ y∈Q,p.eval x y=M x y

omit [Fintype X] [Fintype Y] in
theorem row_join (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (tag : X→Bool) (a : Bool→ℕ)
    (h : ∀ b,Small M (MultiplicativeFoldProtocol.side P tag b) Q (a b)) :
    Small M P Q (a false+a true) := by
  obtain ⟨p₁,c₁,h₁⟩ := h true
  obtain ⟨p₀,c₀,h₀⟩ := h false
  refine ⟨.alice tag p₁ p₀,?_,?_⟩
  · exact (Nat.add_le_add c₁ c₀).trans_eq (Nat.add_comm ..)
  · intro x hx y hy
    cases e:tag x
    · simpa only [Protocol.eval,e,ite_false,Bool.false_eq_true] using h₀ x (mem_filter.mpr ⟨hx,e⟩) y hy
    · simpa only [Protocol.eval,e,ite_true] using h₁ x (mem_filter.mpr ⟨hx,e⟩) y hy

omit [Fintype X] [Fintype Y] in
theorem col_join (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (tag : Y→Bool) (a : Bool→ℕ)
    (h : ∀ b,Small M P (MultiplicativeFoldProtocol.side Q tag b) (a b)) :
    Small M P Q (a false+a true) := by
  obtain ⟨p₁,c₁,h₁⟩ := h true
  obtain ⟨p₀,c₀,h₀⟩ := h false
  refine ⟨.bob tag p₁ p₀,?_,?_⟩
  · exact (Nat.add_le_add c₁ c₀).trans_eq (Nat.add_comm ..)
  · intro x hx y hy
    cases e:tag y
    · simpa only [Protocol.eval,e,ite_false,Bool.false_eq_true] using h₀ x hx y (mem_filter.mpr ⟨hy,e⟩)
    · simpa only [Protocol.eval,e,ite_true] using h₁ x hx y (mem_filter.mpr ⟨hy,e⟩)

omit [Fintype X] [Fintype Y] in
theorem tree (M : Matrix X Y ℤ) (A : Matrix X Y ℝ) (c : ℕ)
    (localData : ∀ (P : Finset X) (Q : Finset Y),0<(sectionMatrix A P Q).rank →
      Solves M P Q c ∨ Additive A P Q ∨ Additive A.transpose Q P) :
    ∀ P Q,0<(sectionMatrix A P Q).rank → Small M P Q ((sectionMatrix A P Q).rank*2^c) := by
  classical
  intro P Q
  generalize eqn : (sectionMatrix A P Q).rank=r
  induction r using Nat.strong_induction_on generalizing P Q with
  | h r ih =>
    intro pos
    rcases localData P Q (eqn.symm ▸ pos) with done | row | col
    · obtain ⟨p,cost,ok⟩ := done
      exact ⟨p,(ProtocolBalance.leaves_le_pow_cost p).trans ((Nat.pow_le_pow_right (by decide) cost).trans
        (Nat.le_mul_of_pos_left _ pos)),ok⟩
    · obtain ⟨tag,live,add⟩ := row
      let s (b:Bool) := (sectionMatrix A (MultiplicativeFoldProtocol.side P tag b) Q).rank
      change s false+s true≤_ at add
      rw [eqn] at add
      change ∀b,0<s b at live
      have smaller (b) : s b<r := by
        have a := live true
        have h := live false
        cases b <;> omega
      obtain ⟨p,size,ok⟩ := row_join M P Q tag (fun b ↦ s b*2^c)
        (fun b ↦ ih _ (smaller b) _ _ rfl (live b))
      exact ⟨p,size.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ add),ok⟩
    · obtain ⟨tag,live,add⟩ := col
      let s (b:Bool) := (sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag b)).rank
      have rk (b:Bool) : (sectionMatrix A.transpose (MultiplicativeFoldProtocol.side Q tag b) P).rank=s b :=
        (sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag b)).rank_transpose
      have base : (sectionMatrix A.transpose Q P).rank=r := (sectionMatrix A P Q).rank_transpose.trans eqn
      have positive (b) : 0<s b := (rk b) ▸ live b
      rw [rk,rk,base] at add
      have smaller (b) : s b<r := by have := positive true; have := positive false; cases b <;> omega
      obtain ⟨p,size,ok⟩ := col_join M P Q tag (fun b ↦ s b*2^c)
        (fun b ↦ ih _ (smaller b) _ _ rfl (positive b))
      exact ⟨p,size.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ add),ok⟩

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (d c : ℕ)
    (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),0<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ Additive (signMatrix M) P Q ∨ Additive (signMatrix M).transpose Q P) :
    ∃ p : Protocol X Y,p.cost≤4*(d+c)+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let P := (univ:Finset X)
  let Q := (univ:Finset Y)
  by_cases zero : (sectionMatrix A P Q).rank=0
  · obtain ⟨p,cost,ok⟩ := MultiplicativeFoldProtocol.zero_terminal M P Q c zero
    exact ⟨p,by omega,fun x y ↦ ok x (mem_univ _) y (mem_univ _)⟩
  obtain ⟨p,size,ok⟩ := tree M A c localData P Q (Nat.pos_of_ne_zero zero)
  have rk := (IntegerRankReduction.submatrix_le A (Subtype.val : P→X) (Subtype.val : Q→Y)).trans
    ((sign_rank M binary).trans top)
  have count : ProtocolBalance.leaves p≤2^(d+c) :=
    size.trans ((Nat.mul_le_mul_right _ rk).trans_eq (pow_add ..).symm)
  obtain ⟨out,cost,same⟩ := ProtocolBalance.balance p (d+c) count
  exact ⟨out,cost,fun x y ↦ (same x y).trans (ok x (mem_univ _) y (mem_univ _))⟩

end LogRank.RankAdditiveProtocol
