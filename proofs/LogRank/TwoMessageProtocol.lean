import proofs.LogRank.XorCoverProtocol

/-! Alice announces a row class and Bob announces a column class that may
depend on Alice's announcement. The subsequent protocol runs on this cell. -/

namespace LogRank.TwoMessageProtocol

open Matrix LogRank.XorCoverProtocol LogRank.UniversalCompletion LogRank.ResidueProtocol
open scoped Pointwise

abbrev RowCell {X I : Type*} (tag : X → I) (i : I) := {x : X // tag x=i}
abbrev ColCell {Y I J : Type*} (reply : I → Y → J) (i : I) (j : J) := {y : Y // reply i y=j}

def cell {X Y I J : Type*} (M : Matrix X Y ℤ) (tag : X → I) (reply : I → Y → J) (i : I) (j : J) :
    Matrix (RowCell tag i) (ColCell reply i j) ℤ := M.submatrix Subtype.val Subtype.val

/-- Each player announces a cell label. The total depth adds both message
lengths to the local worst-case cost. Empty cells never require a protocol. -/
theorem compose {X Y I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix X Y ℤ) (tag : X → I) (reply : I → Y → J) (a b c : ℕ)
    (hI : Fintype.card I ≤ 2^a) (hJ : Fintype.card J ≤ 2^b)
    (localProtocols : ∀ i j, Nonempty (RowCell tag i) → Nonempty (ColCell reply i j) →
      ∃ p : Protocol (RowCell tag i) (ColCell reply i j), p.cost ≤ c ∧
        ∀ x y, p.eval x y = cell M tag reply i j x y) :
    ∃ p : Protocol X Y, p.cost ≤ a+b+c ∧ ∀ x y, p.eval x y = M x y := by
  classical
  have liftCell (i : I) (j : J) : ∃ p : Protocol X Y, p.cost ≤ c ∧
      ∀ x y, tag x=i → reply i y=j → p.eval x y = M x y := by
    by_cases used : Nonempty (RowCell tag i) ∧ Nonempty (ColCell reply i j)
    · let row (x : X) : RowCell tag i := if h : tag x=i then ⟨x,h⟩ else Classical.choice used.1
      let col (y : Y) : ColCell reply i j := if h : reply i y=j then ⟨y,h⟩ else Classical.choice used.2
      obtain ⟨p,hp,ep⟩ := localProtocols i j used.1 used.2
      refine ⟨p.restrict row col, by simpa only [Protocol.cost_restrict] using hp, ?_⟩
      intro x y hx hy
      rw [Protocol.eval_restrict, ep]
      simp [cell,Matrix.submatrix,row,col,hx,hy]
    · refine ⟨.leaf 0,Nat.zero_le _,?_⟩
      intro x y hx hy
      exact (used ⟨⟨⟨x,hx⟩⟩,⟨⟨y,hy⟩⟩⟩).elim
  choose sub hs es using liftCell
  have second (i : I) : ∃ p : Protocol X Y, p.cost ≤ b+c ∧
      ∀ x y, tag x=i → p.eval x y = M x y := by
    obtain ⟨p,hp,ep⟩ := announce b c hJ (reply i) (fun j ↦ swap (sub i j))
      (fun j ↦ by simpa only [swap_cost] using hs i j)
    refine ⟨swap p,by simpa only [swap_cost] using hp,?_⟩
    intro x y hx
    rw [swap_eval, ep, swap_eval]
    exact es i _ x y hx rfl
  choose next hnext enext using second
  obtain ⟨p,hp,ep⟩ := announce a (b+c) hI tag next hnext
  exact ⟨p,by omega,fun x y ↦ (ep x y).trans (enext _ x y rfl)⟩

/-- Alice names one of at most 2^d distinct Boolean rows and Bob announces
its entry in his column. -/
theorem few_rows {X Y : Type*} [Fintype X] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y=0 ∨ M x y=1) (d : ℕ) (hrows : (rows M).card ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ d+1 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  let msg (x : X) : rows M := ⟨rowBits M x,(mem_rows M _).mpr ⟨x,rfl⟩⟩
  let out (r : rows M) : Protocol X Y := .bob (fun y ↦ decide (r.val y=1)) (.leaf 1) (.leaf 0)
  obtain ⟨p,hp,ep⟩ := announce d 1 (by simpa only [Fintype.card_coe] using hrows) msg out
    (fun _ ↦ le_rfl)
  refine ⟨p,hp,?_⟩
  intro x y
  rw [ep]
  rcases hM x y with h|h <;> simp [out,Protocol.eval,msg,rowBits,h]

/-- A conditional Bob response followed by encoding a local row profile gives
a public output in at most a+b+d+1 bits. -/
theorem of_cell_rows {X Y I J : Type*} [Fintype X] [Fintype I] [Fintype J] [DecidableEq I]
    (M : Matrix X Y ℤ) (hM : ∀ x y, M x y=0 ∨ M x y=1) (tag : X → I) (reply : I → Y → J)
    (a b d : ℕ) (hI : Fintype.card I ≤ 2^a) (hJ : Fintype.card J ≤ 2^b)
    (hrows : ∀ i j, (rows (cell M tag reply i j)).card ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ a+b+d+1 ∧ ∀ x y, p.eval x y = M x y := by
  obtain ⟨p,hp,ep⟩ := compose M tag reply a b (d+1) hI hJ (fun i j _ _ ↦
    few_rows (cell M tag reply i j) (fun x y ↦ hM x.val y.val) d (hrows i j))
  exact ⟨p,by omega,ep⟩

/-- A p-element family, padded with zero, has doubling ratio at most p+1. -/
theorem padded_doubling {V : Type*} [AddCommMonoid V] [DecidableEq V] (S : Finset V) (p : ℕ)
    (hS : S.card ≤ p) :
    (insert 0 S + insert 0 S).card ≤ (p+1)*(insert 0 S).card := by
  have size : (insert 0 S).card ≤ p+1 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hS _)
  exact Finset.card_add_le.trans (Nat.mul_le_mul_right _ size)

end LogRank.TwoMessageProtocol
