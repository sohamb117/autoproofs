import proofs.LogRank.HybridMassProtocol

/-! Interleave additive mass cuts with bounded sequences of public slab
removals. The sequence need only reduce mass once, at its endpoint. -/

namespace LogRank.BatchMassProtocol

open Finset Matrix UniversalCompletion RankCutProtocol RankAdditiveProtocol
open MultiplicativeFoldProtocol (Solves side)

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A sequence of t nested pairs of hard label sets. Each discarded
row or column slab is cheap on the rectangle at the time of removal. -/
inductive ExitPath (M : Matrix X Y ℤ) (b : ℕ) :
    Finset X → Finset Y → Finset X → Finset Y → ℕ → Prop where
  | done (P : Finset X) (Q : Finset Y) : ExitPath M b P Q P Q 0
  | cut {P A H : Finset X} {Q B K : Finset Y} {t : ℕ} :
      A ⊆ P → B ⊆ Q → Works M (P \ A) Q b → Works M P (Q \ B) b →
      ExitPath M b A B H K t → ExitPath M b P Q H K (t+1)

omit [Fintype X] [Fintype Y] in
/-- Both endpoint label sets are contained in their corresponding
starting sets, including for the zero-step path. -/
theorem ExitPath.subsets {M : Matrix X Y ℤ} {b t : ℕ} {P H : Finset X} {Q K : Finset Y}
    (path : ExitPath M b P Q H K t) : H⊆P ∧ K⊆Q := by
  induction path with
  | done P Q => exact ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩
  | cut rows cols _ _ _ ih => exact ⟨ih.1.trans rows,ih.2.trans cols⟩

omit [Fintype X] [Fintype Y] in
/-- Replace the last hard core with an n-leaf tree. Each preceding
round adds at most two terminal trees of at most 2^b leaves apiece. -/
theorem graft {M : Matrix X Y ℤ} {b t n : ℕ} {P H : Finset X} {Q K : Finset Y}
    (path : ExitPath M b P Q H K t) (core : Small M H K n) :
    Small M P Q (n+2*t*2^b) := by
  induction path with
  | done P Q => simpa using core
  | @cut P A H Q B K t _ _ rows cols _ ih =>
    obtain ⟨p,cap,ok⟩ := HybridMassProtocol.peel M P A Q B b _
      (SignedRankTerminal.ambient M _ _ b rows) (SignedRankTerminal.ambient M _ _ b cols) (ih core)
    exact ⟨p,cap.trans_eq (by ring),ok⟩

/-- A batch ends either at a strictly smaller mass or at an independently
cheap terminal rectangle. All intermediate masses are unrestricted. -/
def Batch (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (c T : ℕ)
    (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ (H : Finset X) (K : Finset Y) (t : ℕ), t≤T ∧ ExitPath M c P Q H K t ∧
    (μ H K<μ P Q ∨ Solves M H K c)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem cheap {M : Matrix X Y ℤ} {P : Finset X} {Q : Finset Y} {c : ℕ}
    (works : Solves M P Q c) : Small M P Q (2^c) := by
  obtain ⟨p,cost,ok⟩ := works
  exact ⟨p,(ProtocolBalance.leaves_le_pow_cost p).trans (Nat.pow_le_pow_right (by decide) cost),ok⟩

omit [Fintype X] [Fintype Y] in
/-- The budget per unit of mass covers all exits of one maximal batch
and one terminal core. Additive cuts divide the same budget. -/
theorem tree (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (c T : ℕ)
    (positive : ∀ P Q,0<μ P Q)
    (localData : ∀ P Q,Solves M P Q c ∨ Batch M μ c T P Q ∨ RankMassProtocol.Row μ P Q ∨ RankMassProtocol.Col μ P Q) :
    ∀ P Q,Small M P Q (μ P Q*((2*T+1)*2^c)) := by
  let unit := (2*T+1)*2^c
  have terminal_cap : 2^c≤unit := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  intro P Q
  generalize eqn : μ P Q=m
  induction m using Nat.strong_induction_on generalizing P Q with
  | h m ih =>
    have positiveM : 0<m := eqn ▸ positive P Q
    have fits : unit≤m*unit := Nat.le_mul_of_pos_left _ positiveM
    rcases localData P Q with terminal | batch | row | col
    · obtain ⟨p,cap,ok⟩ := cheap terminal
      exact ⟨p,cap.trans (terminal_cap.trans fits),ok⟩
    · obtain ⟨H,K,t,time,path,finish⟩ := batch
      have exits : 2*t*2^c ≤ 2*T*2^c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 time)
      rcases finish with smaller | terminal
      · rw [eqn] at smaller
        obtain ⟨p,cap,ok⟩ := graft path (ih _ smaller H K rfl)
        refine ⟨p,cap.trans ?_,ok⟩
        calc μ H K*unit+2*t*2^c ≤ μ H K*unit+unit := Nat.add_le_add_left
               (exits.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) _
             _ = (μ H K+1)*unit := (Nat.succ_mul ..).symm
             _ ≤ m*unit := Nat.mul_le_mul_right _ smaller
      · obtain ⟨p,cap,ok⟩ := graft path (cheap terminal)
        refine ⟨p,cap.trans (le_trans ?_ fits),ok⟩
        calc 2^c+2*t*2^c ≤ 2^c+2*T*2^c := Nat.add_le_add_left exits _
             _ = unit := by dsimp [unit]; ring
    · obtain ⟨tag,sum⟩ := row
      let n (b : Bool) := μ (side P tag b) Q
      change n false+n true≤μ P Q at sum
      rw [eqn] at sum
      have down (b : Bool) : n b<m := by
        have lo : 0<n false := positive _ _
        have hi : 0<n true := positive _ _
        cases b <;> omega
      obtain ⟨p,cap,ok⟩ := row_join M P Q tag (fun b ↦ n b*unit) (fun b ↦ ih _ (down b) _ _ rfl)
      exact ⟨p,cap.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ sum),ok⟩
    · obtain ⟨tag,sum⟩ := col
      let n (b : Bool) := μ P (side Q tag b)
      change n false+n true≤μ P Q at sum
      rw [eqn] at sum
      have down (b : Bool) : n b<m := by
        have lo : 0<n false := positive _ _
        have hi : 0<n true := positive _ _
        cases b <;> omega
      obtain ⟨p,cap,ok⟩ := col_join M P Q tag (fun b ↦ n b*unit) (fun b ↦ ih _ (down b) _ _ rfl)
      exact ⟨p,cap.trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ sum),ok⟩

theorem protocol (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (c T d : ℕ)
    (positive : ∀ P Q,0<μ P Q)
    (localData : ∀ P Q,Solves M P Q c ∨ Batch M μ c T P Q ∨ RankMassProtocol.Row μ P Q ∨ RankMassProtocol.Col μ P Q)
    (top : μ univ univ≤2^d) :
    ∃ p : Protocol X Y,p.cost≤4*(d+c+Nat.clog 2 (2*T+1))+1 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,cap,ok⟩ := tree M μ c T positive localData univ univ
  let k := Nat.clog 2 (2*T+1)
  have exits : 2*T+1 ≤ 2^k := Nat.le_pow_clog (by decide : 1<2) _
  have bound : ProtocolBalance.leaves p ≤ 2^(d+c+k) := calc
    _ ≤ μ univ univ*((2*T+1)*2^c) := cap
    _ ≤ 2^d*(2^k*2^c) := Nat.mul_le_mul top (Nat.mul_le_mul_right _ exits)
    _ = _ := by rw [pow_add,pow_add]; ring
  obtain ⟨q,depth,same⟩ := ProtocolBalance.balance p (d+c+k) bound
  exact ⟨q,depth,fun x y ↦ (same x y).trans (ok x (mem_univ _) y (mem_univ _))⟩

end
end LogRank.BatchMassProtocol
