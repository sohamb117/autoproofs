import proofs.LogRank.SignedRankTerminal

/-! A terminal protocol on the common hard core lifts to the original
rectangle once the discarded row and column slabs have cheap protocols. -/

namespace LogRank.CoreTerminal

open Finset Matrix UniversalCompletion RankCutProtocol
open MultiplicativeFoldProtocol (Solves)

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Alice tests membership in H. On its hard branch Bob tests membership
in T; the two discarded slabs or the joint core determine the answer. -/
theorem lift (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (H : Finset X) (T : Finset Y)
    (b c : ℕ) (rows : Works M (P \ H) Q b) (cols : Works M P (Q \ T) b)
    (core : Solves M H T c) : Solves M P Q (max b c+2) := by
  classical
  obtain ⟨row,rcost,rok⟩ := SignedRankTerminal.ambient M _ _ b rows
  obtain ⟨col,ccost,cok⟩ := SignedRankTerminal.ambient M _ _ b cols
  obtain ⟨center,hcost,hok⟩ := core
  let p : Protocol X Y := .alice (fun x ↦ decide (x∈H)) (.bob (fun y ↦ decide (y∈T)) center col) row
  refine ⟨p,?_,?_⟩
  · change max (max center.cost col.cost+1) row.cost+1 ≤ max b c+2
    omega
  · intro x hx y hy
    by_cases h:x∈H
    · by_cases t:y∈T
      · simpa only [p,Protocol.eval,decide_eq_true h,decide_eq_true t,ite_true] using hok x h y t
      · simpa only [p,Protocol.eval,decide_eq_true h,decide_eq_false t,Bool.false_eq_true,ite_true,ite_false]
          using cok x hx y (mem_sdiff.mpr ⟨hy,t⟩)
    · simpa only [p,Protocol.eval,decide_eq_false h,Bool.false_eq_true,ite_false]
        using rok x (mem_sdiff.mpr ⟨hx,h⟩) y hy

/-- If the rectangle exceeds the lifted budget, its joint core exceeds c. -/
theorem hard_core (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (H : Finset X) (T : Finset Y)
    (b c : ℕ) (rows : Works M (P \ H) Q b) (cols : Works M P (Q \ T) b)
    (hard : ¬ Solves M P Q (max b c+2)) : ¬ Solves M H T c :=
  fun center ↦ hard (lift M P Q H T b c rows cols center)

omit [DecidableEq X] [DecidableEq Y] in
/-- Either empty input set admits a zero-cost leaf. -/
theorem nonempty (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (c : ℕ)
    (hard : ¬ Solves M P Q c) : P.Nonempty ∧ Q.Nonempty := by
  constructor
  · by_contra h
    exact hard ⟨.leaf 0,Nat.zero_le _,fun x hx ↦ (h ⟨x,hx⟩).elim⟩
  · by_contra h
    exact hard ⟨.leaf 0,Nat.zero_le _,fun _ _ y hy ↦ (h ⟨y,hy⟩).elim⟩

end LogRank.CoreTerminal
