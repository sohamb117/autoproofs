import proofs.LogRank.UniversalCompletion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A deterministic protocol of depth d contains a monochromatic rectangle
occupying at least a 2^(-d) fraction of every chosen input rectangle. -/

namespace LogRank.UniversalCompletion.Protocol

variable {X Y : Type*}

private theorem half {D : Type*} (P : Finset D) (q : D → Bool) :
    ∃ b : Bool, P.card ≤ 2*(P.filter (fun x ↦ q x=b)).card := by
  classical
  have eqn := Finset.filter_card_add_filter_neg_card_eq_card (s:=P) (fun x ↦ q x=true)
  have eqf : P.filter (fun x ↦ ¬ q x=true) = P.filter (fun x ↦ q x=false) := by simp
  rw [eqf] at eqn
  by_cases h : P.card ≤ 2*(P.filter (fun x ↦ q x=true)).card
  · exact ⟨true,h⟩
  · exact ⟨false,by omega⟩

private theorem double_budget (a d s t : ℕ) (hd : a≤d) (h : s≤2^a*t) :
    2*s ≤ 2^(d+1)*t := by
  rw [pow_succ,Nat.mul_comm (2^d) 2,mul_assoc]
  exact Nat.mul_le_mul_left 2 (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)))

theorem rectangle (pr : Protocol X Y) (P : Finset X) (Q : Finset Y) :
    ∃ L ⊆ P, ∃ S ⊆ Q, ∃ c : ℤ,
      (∀ x ∈ L, ∀ y ∈ S, pr.eval x y = c) ∧
      P.card*Q.card ≤ 2^pr.cost*(L.card*S.card) := by
  classical
  induction pr generalizing P Q with
  | leaf c =>
    exact ⟨P,Finset.Subset.rfl,Q,Finset.Subset.rfl,c,fun _ _ _ _ ↦ rfl,by simp [cost]⟩
  | alice q yes no ihY ihN =>
    obtain ⟨b,hb⟩ := half P q
    let T := P.filter (fun x ↦ q x=b)
    have run (s : Protocol X Y) (e : ∀ x ∈ T, ∀ y, (alice q yes no).eval x y = s.eval x y)
        (hs : s.cost ≤ max yes.cost no.cost)
        (ih : ∃ L ⊆ T, ∃ S ⊆ Q, ∃ c, (∀ x ∈ L, ∀ y ∈ S, s.eval x y=c) ∧
          T.card*Q.card ≤ 2^s.cost*(L.card*S.card)) :
        ∃ L ⊆ P, ∃ S ⊆ Q, ∃ c : ℤ, (∀ x ∈ L, ∀ y ∈ S, (alice q yes no).eval x y=c) ∧
          P.card*Q.card ≤ 2^(alice q yes no).cost*(L.card*S.card) := by
      obtain ⟨L,hL,S,hS,c,ev,sz⟩ := ih
      refine ⟨L,hL.trans (Finset.filter_subset ..),S,hS,c,fun x hx y hy ↦ (e x (hL hx) y).trans (ev x hx y hy),?_⟩
      apply (Nat.mul_le_mul_right Q.card hb).trans
      rw [mul_assoc]
      exact double_budget _ _ _ _ hs sz
    cases b with
    | false => exact run no (fun x hx y ↦ by simp [eval,(Finset.mem_filter.mp hx).2]) (Nat.le_max_right ..) (ihN T Q)
    | true => exact run yes (fun x hx y ↦ by simp [eval,(Finset.mem_filter.mp hx).2]) (Nat.le_max_left ..) (ihY T Q)
  | bob q yes no ihY ihN =>
    obtain ⟨b,hb⟩ := half Q q
    let T := Q.filter (fun y ↦ q y=b)
    have run (s : Protocol X Y) (e : ∀ y ∈ T, ∀ x, (bob q yes no).eval x y = s.eval x y)
        (hs : s.cost ≤ max yes.cost no.cost)
        (ih : ∃ L ⊆ P, ∃ S ⊆ T, ∃ c, (∀ x ∈ L, ∀ y ∈ S, s.eval x y=c) ∧
          P.card*T.card ≤ 2^s.cost*(L.card*S.card)) :
        ∃ L ⊆ P, ∃ S ⊆ Q, ∃ c : ℤ, (∀ x ∈ L, ∀ y ∈ S, (bob q yes no).eval x y=c) ∧
          P.card*Q.card ≤ 2^(bob q yes no).cost*(L.card*S.card) := by
      obtain ⟨L,hL,S,hS,c,ev,sz⟩ := ih
      refine ⟨L,hL,S,hS.trans (Finset.filter_subset ..),c,fun x hx y hy ↦ (e y (hS hy) x).trans (ev x hx y hy),?_⟩
      apply (Nat.mul_le_mul_left P.card hb).trans
      rw [Nat.mul_left_comm]
      exact double_budget _ _ _ _ hs sz
    cases b with
    | false => exact run no (fun y hy x ↦ by simp [eval,(Finset.mem_filter.mp hy).2]) (Nat.le_max_right ..) (ihN P T)
    | true => exact run yes (fun y hy x ↦ by simp [eval,(Finset.mem_filter.mp hy).2]) (Nat.le_max_left ..) (ihY P T)

end LogRank.UniversalCompletion.Protocol
