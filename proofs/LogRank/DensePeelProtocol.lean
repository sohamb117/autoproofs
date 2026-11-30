import proofs.LogRank.CentroidProtocol

/-! Compressing a sequence of one-player tests along its all-negative path.
The pieces of rows and columns removed by the sequence define a public grid.
The owners announce one grid label each and run the protocol for that cell. -/

namespace LogRank.DensePeelProtocol

open Matrix RankCutProtocol UniversalCompletion

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- A sequence of t row or column tests, each with a b-bit protocol on
a positive answer, and one final b-bit protocol after all negative answers. -/
inductive Peel (M : Matrix X Y ℤ) (b : ℕ) : Finset X → Finset Y → ℕ → Prop where
  | stop {P Q} : Works M P Q b → Peel M b P Q 0
  | row {P Q L t} : L ⊆ P → Works M L Q b → Peel M b (P \ L) Q t → Peel M b P Q (t+1)
  | col {P Q S t} : S ⊆ Q → Works M P S b → Peel M b P (Q \ S) t → Peel M b P Q (t+1)

private def Grid (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (t b : ℕ) : Prop :=
  ∃ A : ℕ → Finset X, ∃ B : ℕ → Finset Y,
    (∀ i, A i ⊆ P) ∧ (∀ j, B j ⊆ Q) ∧
    (∀ x ∈ P, ∃ i, i ≤ t ∧ x ∈ A i) ∧ (∀ y ∈ Q, ∃ j, j ≤ t ∧ y ∈ B j) ∧
    (∀ i j, Works M (A i) (B j) b)

private theorem grid {M : Matrix X Y ℤ} {P : Finset X} {Q : Finset Y} {b t : ℕ}
    (steps : Peel M b P Q t) : Grid M P Q t b := by
  induction steps with
  | stop work =>
    exact ⟨fun _ ↦ _,fun _ ↦ _,fun _ ↦ Finset.Subset.rfl,fun _ ↦ Finset.Subset.rfl,
      fun x hx ↦ ⟨0,le_rfl,hx⟩,fun y hy ↦ ⟨0,le_rfl,hy⟩,fun _ _ ↦ work⟩
  | @row P Q L t hL work _ ih =>
    obtain ⟨A,B,hA,hB,coverA,coverB,cells⟩ := ih
    let C : ℕ → Finset X := fun n ↦ Nat.casesOn n L A
    refine ⟨C,B,?_,hB,?_,?_,?_⟩
    · intro i
      cases i with
      | zero => exact hL
      | succ k => exact (hA k).trans Finset.sdiff_subset
    · intro x hx
      by_cases hi : x ∈ L
      · exact ⟨0,Nat.zero_le _,hi⟩
      · obtain ⟨i,le,mem⟩ := coverA x (Finset.mem_sdiff.mpr ⟨hx,hi⟩)
        exact ⟨i+1,Nat.succ_le_succ le,mem⟩
    · intro y hy
      obtain ⟨j,le,mem⟩ := coverB y hy
      exact ⟨j,Nat.le_succ_of_le le,mem⟩
    · intro i j
      cases i with
      | zero => exact CentroidProtocol.restrict_works M work Finset.Subset.rfl (hB j) le_rfl
      | succ k => exact cells k j
  | @col P Q S t hS work _ ih =>
    obtain ⟨A,B,hA,hB,coverA,coverB,cells⟩ := ih
    let C : ℕ → Finset Y := fun n ↦ Nat.casesOn n S B
    refine ⟨A,C,hA,?_,?_,?_,?_⟩
    · intro j
      cases j with
      | zero => exact hS
      | succ k => exact (hB k).trans Finset.sdiff_subset
    · intro x hx
      obtain ⟨i,le,mem⟩ := coverA x hx
      exact ⟨i,Nat.le_succ_of_le le,mem⟩
    · intro y hy
      by_cases hi : y ∈ S
      · exact ⟨0,Nat.zero_le _,hi⟩
      · obtain ⟨j,le,mem⟩ := coverB y (Finset.mem_sdiff.mpr ⟨hy,hi⟩)
        exact ⟨j+1,Nat.succ_le_succ le,mem⟩
    · intro i j
      cases j with
      | zero => exact CentroidProtocol.restrict_works M work (hA i) Finset.Subset.rfl le_rfl
      | succ k => exact cells i k

/-- Two h-bit announcements identify a cheap cell after up to 2^h−1 tests. -/
theorem compressed {M : Matrix X Y ℤ} {P : Finset X} {Q : Finset Y} {b t h : ℕ}
    (steps : Peel M b P Q t) (labels : t+1 ≤ 2^h) : Works M P Q (2*h+b) := by
  classical
  obtain ⟨A,B,_,_,coverA,coverB,cells⟩ := grid steps
  have rowCover (x : P) : ∃ i : Fin (t+1), x.val ∈ A i := by
    obtain ⟨i,hi,mem⟩ := coverA x.val x.property
    exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,mem⟩
  have colCover (y : Q) : ∃ j : Fin (t+1), y.val ∈ B j := by
    obtain ⟨j,hj,mem⟩ := coverB y.val y.property
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,mem⟩
  let tag (x : P) := (rowCover x).choose
  let reply (_ : Fin (t+1)) (y : Q) := (colCover y).choose
  have count : Fintype.card (Fin (t+1)) ≤ 2^h := by simpa only [Fintype.card_fin] using labels
  obtain ⟨p,hp,correct⟩ := TwoMessageProtocol.compose (sectionMatrix M P Q) tag reply h h b count count
    (fun i j _ _ ↦ by
      obtain ⟨q,hq,evaluate⟩ := cells i j
      let xMap (x : TwoMessageProtocol.RowCell tag i) : A i := ⟨x.val.val,by
        have mem := (rowCover x.val).choose_spec
        change x.val.val ∈ A (tag x.val) at mem
        rwa [x.property] at mem⟩
      let yMap (y : TwoMessageProtocol.ColCell reply i j) : B j := ⟨y.val.val,by
        have mem := (colCover y.val).choose_spec
        change y.val.val ∈ B (reply i y.val) at mem
        rwa [y.property] at mem⟩
      exact ⟨q.restrict xMap yMap,by simpa only [Protocol.cost_restrict] using hq,
        fun x y ↦ (Protocol.eval_restrict ..).trans (evaluate (xMap x) (yMap y))⟩)
  exact ⟨p,by omega,correct⟩

end LogRank.DensePeelProtocol
