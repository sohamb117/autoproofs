import proofs.LogRank.ProtocolRefine
import proofs.LogRank.SignedPivotCover
import proofs.LogRank.SignedCoverOutput

/-! With at most k possible simultaneous witnesses, first test for k
of them using an unambiguous cover. On each transcript rectangle that
fails the test, repeat with k−1. This is the bounded-witness method of
Karchmer, Newman, Saks and Wigderson. -/

namespace LogRank.BoundedWitnessProtocol

open Finset UniversalCompletion SignedPivot ProtocolRefine

variable {X Y I : Type*} [Fintype I]

private theorem restricted [Fintype J] (A : J→X→Bool) (B : J→Y→Bool) (P : Finset X) (Q : Finset Y)
    (single : ∀ x∈P,∀ y∈Q,(hits A B x y).card≤1) (h : ℕ) (cap : Fintype.card J+1≤2^h) :
    Solves (fun x y ↦ ((hits A B x y).card:ℤ)) P Q (h*(2*h+1)) := by
  classical
  let U (i : J) (x : X) := decide (x∈P) && A i x
  let V (i : J) (y : Y) := decide (y∈Q) && B i y
  have eqn (x y) : hits U V x y=if x∈P ∧ y∈Q then hits A B x y else ∅ := by
    ext i
    by_cases l : x∈P <;> by_cases r : y∈Q <;> simp [hits,U,V,l,r]
  have one (x y) : (hits U V x y).card≤1 := by
    rw [eqn]; split
    · rename_i yes; exact single x yes.1 y yes.2
    · simp
  obtain ⟨p,cost,ev⟩ := SignedCoverOutput.protocol U V one h cap
  exact ⟨p,cost,fun x hx y hy ↦ by simp [ev,eqn,hx,hy]⟩

/-- Cost bound uniform across all t≤k stages. -/
def bits (k l : ℕ) := let h := l*k+1; k*(h*(2*h+1))

/-- Exact intersection cardinality under a bounded-cross-intersection
promise. The players need no extra output decoder. -/
theorem exact_count [Fintype X] [Fintype Y] (A : I→X→Bool) (B : I→Y→Bool)
    (k l : ℕ) (labels : Fintype.card I≤2^l) (bounded : ∀ x y,(hits A B x y).card≤k) :
    ∃ p : Protocol X Y,p.cost≤bits k l ∧ ∀ x y,p.eval x y=((hits A B x y).card:ℤ) := by
  classical
  let h := l*k+1
  let c := h*(2*h+1)
  let goal (x y) : ℤ := (hits A B x y).card
  have go (t : ℕ) (small : t≤k) (P : Finset X) (Q : Finset Y)
      (bound : ∀ x∈P,∀ y∈Q,(hits A B x y).card≤t) : Solves goal P Q (t*c) := by
    induction t generalizing P Q with
    | zero =>
      refine ⟨.leaf 0,by simp [Protocol.cost],fun x hx y hy ↦ ?_⟩
      change (0:ℤ)=((hits A B x y).card:ℤ)
      have := bound x hx y hy
      omega
    | succ t ih =>
      obtain ⟨U,V,expand⟩ := SignedPivotCover.expand A B (t+1)
      have single (x) (hx : x∈P) (y) (hy : y∈Q) : (hits U V x y).card≤1 := by
        rw [expand]
        rcases (bound x hx y hy).lt_or_eq with lt|eq
        · rw [Nat.choose_eq_zero_of_lt lt]; omega
        · simp [eq]
      have names : Fintype.card (SignedPivotCover.Index I (t+1))+1≤2^h := by
        rw [SignedPivotCover.index_card]
        have a := (Nat.choose_le_pow (Fintype.card I) (t+1)).trans (Nat.pow_le_pow_left labels _)
        rw [←pow_mul] at a
        have b := a.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left l small))
        have := Nat.two_pow_pos (l*k)
        dsimp only [h]; rw [pow_succ]; omega
      obtain ⟨p,cost,ev⟩ := restricted U V P Q single h names
      obtain ⟨q,depth,correct⟩ : Solves goal P Q (p.cost+t*c) := by
        apply ProtocolRefine.refine
        intro L subL S subS z fixed
        have atLeaf (x) (hx : x∈L) (y) (hy : y∈S) : (((hits A B x y).card.choose (t+1)):ℤ)=z := by
          rw [←expand]
          exact (ev x (subL hx) y (subS hy)).symm.trans (fixed x hx y hy)
        by_cases miss : z=0
        · apply ih (by omega) L S
          intro x hx y hy
          have eq := atLeaf x hx y hy
          have le := bound x (subL hx) y (subS hy)
          by_contra! gt
          have full : (hits A B x y).card=t+1 := by omega
          simp [full,miss] at eq
        · refine ⟨.leaf (t+1),Nat.zero_le _,fun x hx y hy ↦ ?_⟩
          have eq := atLeaf x hx y hy
          have lower : t+1≤(hits A B x y).card := by
            by_contra! lt
            rw [Nat.choose_eq_zero_of_lt lt] at eq
            exact miss (by simpa using eq.symm)
          have up := bound x (subL hx) y (subS hy)
          change (t:ℤ)+1=((hits A B x y).card:ℤ)
          omega
      refine ⟨q,?_,correct⟩
      change p.cost≤c at cost
      rw [Nat.succ_mul]; omega
  obtain ⟨p,cost,ev⟩ := go k le_rfl univ univ (fun x _ y _ ↦ bounded x y)
  exact ⟨p,cost,fun x y ↦ ev x (mem_univ _) y (mem_univ _)⟩

end LogRank.BoundedWitnessProtocol
