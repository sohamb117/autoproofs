import proofs.LogRank.RankAdditiveProtocol

/-! A node may spend a bounded amount of rank overlap when its two
child ranks both decrease. Subtracting the overlap budget from each
rank gives an additive leaf bound, including at low-rank terminals. -/

namespace LogRank.RankOverlapBudget

def weight (w r : ℕ) := max 1 (r-w)

theorem positive (w r : ℕ) : 0<weight w r := by unfold weight; omega

/-- Ranks below the cutoff need one terminal leaf. If one child is
already below that cutoff, the other child's strict rank drop pays for it. -/
theorem split (w r a b : ℕ) (hard : w+1<r) (left : a<r) (right : b<r)
    (slack : a+b≤r+w) : weight w a+weight w b≤weight w r := by
  unfold weight
  omega

end LogRank.RankOverlapBudget

namespace LogRank.RankMassProtocol

open Finset Matrix UniversalCompletion
open MultiplicativeFoldProtocol (Solves side)
open RankAdditiveProtocol (Small)

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A public one-bit row query spends at most the parent's mass. -/
def Row (μ : Finset X→Finset Y→ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ tag : X→Bool,μ (side P tag false) Q+μ (side P tag true) Q≤μ P Q

/-- The column player can send the query instead. -/
def Col (μ : Finset X→Finset Y→ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ tag : Y→Bool,μ P (side Q tag false)+μ P (side Q tag true)≤μ P Q

omit [Fintype X] [Fintype Y] in
/-- With positive masses every nonterminal cut strictly decreases the
mass in each child. The resulting tree has at most μ(P,Q)·2^c leaves. -/
theorem tree (M : Matrix X Y ℤ) (μ : Finset X→Finset Y→ℕ) (c : ℕ)
    (positive : ∀ P Q,0<μ P Q)
    (localData : ∀ P Q,Solves M P Q c ∨ Row μ P Q ∨ Col μ P Q) :
    ∀ P Q,Small M P Q (μ P Q*2^c) := by
  intro P Q
  generalize eqn : μ P Q=m
  induction m using Nat.strong_induction_on generalizing P Q with
  | h m ih =>
    rcases localData P Q with done | row | col
    · obtain ⟨p,cost,ok⟩ := done
      have pos := positive P Q
      rw [eqn] at pos
      exact ⟨p,(ProtocolBalance.leaves_le_pow_cost p).trans ((Nat.pow_le_pow_right (by decide) cost).trans
        (Nat.le_mul_of_pos_left _ pos)),ok⟩
    · obtain ⟨tag,bound⟩ := row
      let n (b:Bool) := μ (side P tag b) Q
      change n false+n true≤μ P Q at bound
      rw [eqn] at bound
      have smaller (b:Bool) : n b<m := by
        have l : 0<n false := positive _ _
        have r : 0<n true := positive _ _
        cases b <;> omega
      obtain ⟨p,cap,ok⟩ := RankAdditiveProtocol.row_join M P Q tag (fun b ↦ n b*2^c)
        (fun b ↦ ih (n b) (smaller b) _ _ rfl)
      exact ⟨p,cap.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ bound),ok⟩
    · obtain ⟨tag,bound⟩ := col
      let n (b:Bool) := μ P (side Q tag b)
      change n false+n true≤μ P Q at bound
      rw [eqn] at bound
      have smaller (b:Bool) : n b<m := by
        have l : 0<n false := positive _ _
        have r : 0<n true := positive _ _
        cases b <;> omega
      obtain ⟨p,cap,ok⟩ := RankAdditiveProtocol.col_join M P Q tag (fun b ↦ n b*2^c)
        (fun b ↦ ih (n b) (smaller b) _ _ rfl)
      exact ⟨p,cap.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ bound),ok⟩

theorem protocol (M : Matrix X Y ℤ) (μ : Finset X→Finset Y→ℕ) (c d : ℕ)
    (positive : ∀ P Q,0<μ P Q)
    (localData : ∀ P Q,Solves M P Q c ∨ Row μ P Q ∨ Col μ P Q)
    (top : μ univ univ≤2^d) :
    ∃ p : Protocol X Y,p.cost≤4*(d+c)+1 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,cap,ok⟩ := tree M μ c positive localData univ univ
  have budget : ProtocolBalance.leaves p≤2^(d+c) :=
    cap.trans ((Nat.mul_le_mul_right _ top).trans_eq (pow_add ..).symm)
  obtain ⟨q,cost,same⟩ := ProtocolBalance.balance p (d+c) budget
  exact ⟨q,cost,fun x y ↦ (same x y).trans (ok x (mem_univ _) y (mem_univ _))⟩

/-- The rank statistic ρ may be supplied by any matrix or other
integer-valued state. Its child sums may exceed the parent by w. -/
def RowSlack (ρ : Finset X→Finset Y→ℕ) (w : ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ tag : X→Bool,(∀ b,ρ (side P tag b) Q<ρ P Q) ∧
    ρ (side P tag false) Q+ρ (side P tag true) Q≤ρ P Q+w

def ColSlack (ρ : Finset X→Finset Y→ℕ) (w : ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ tag : Y→Bool,(∀ b,ρ P (side Q tag b)<ρ P Q) ∧
    ρ P (side Q tag false)+ρ P (side Q tag true)≤ρ P Q+w

theorem of_slack (M : Matrix X Y ℤ) (ρ : Finset X→Finset Y→ℕ) (w c d : ℕ)
    (low : ∀ P Q,ρ P Q≤w+1 → Solves M P Q c)
    (high : ∀ P Q,w+1<ρ P Q → Solves M P Q c ∨ RowSlack ρ w P Q ∨ ColSlack ρ w P Q)
    (top : RankOverlapBudget.weight w (ρ univ univ)≤2^d) :
    ∃ p : Protocol X Y,p.cost≤4*(d+c)+1 ∧ ∀ x y,p.eval x y=M x y := by
  let μ (P : Finset X) (Q : Finset Y) := RankOverlapBudget.weight w (ρ P Q)
  apply protocol M μ c d (fun _ _ ↦ RankOverlapBudget.positive ..) _ top
  intro P Q
  by_cases small:ρ P Q≤w+1
  · exact Or.inl (low P Q small)
  have hard := Nat.lt_of_not_ge small
  rcases high P Q hard with done | row | col
  · exact Or.inl done
  · obtain ⟨tag,down,add⟩ := row
    exact Or.inr (Or.inl ⟨tag,RankOverlapBudget.split w _ _ _ hard (down false) (down true) add⟩)
  · obtain ⟨tag,down,add⟩ := col
    exact Or.inr (Or.inr ⟨tag,RankOverlapBudget.split w _ _ _ hard (down false) (down true) add⟩)

end LogRank.RankMassProtocol
