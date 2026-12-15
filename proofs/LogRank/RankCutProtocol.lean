import proofs.LogRank.TwoMessageProtocol
import proofs.LogRank.ProfileProtocol

/-! Adaptive deterministic protocols from hereditary rank-reducing cuts.
Each split costs one bit from each player. -/

namespace LogRank.RankCutProtocol

open Matrix UniversalCompletion XorCoverProtocol
open TwoMessageProtocol

variable {X Y : Type*}

/-- The public one-way bound transmits a column on a spanning list of rows,
then Alice announces its decoded entry. This works over every field. -/
theorem by_rank [Fintype X] [Fintype Y] (K : Type*) [Field K] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y=0 ∨ M x y=1) :
    ∃ p : Protocol X Y, p.cost ≤ (M.map (Int.castRingHom K)).rank+1 ∧
      ∀ x y, p.eval x y = M x y := by
  classical
  let B : Matrix X Y Bool := fun x y ↦ decide (M x y=1)
  have cast : B.map (ProfileProtocol.bitValue K) = M.map (Int.castRingHom K) := by
    ext x y
    rcases hM x y with h|h <;> simp [B,ProfileProtocol.bitValue,h]
  obtain ⟨basis,decode,hw⟩ := ProfileProtocol.one_way_bits B K
  let r := (B.map (ProfileProtocol.bitValue K)).rank
  let send (y : Y) (i : Fin r) := B (basis i) y
  let out (s : Fin r → Bool) : Protocol Y X := .bob (fun x ↦ decode x s) (.leaf 1) (.leaf 0)
  have count : Fintype.card (Fin r → Bool) ≤ 2^r := by simp
  obtain ⟨q,bound,ev⟩ := announce r 1 count send out (fun _ ↦ le_rfl)
  refine ⟨ResidueProtocol.swap q,?_,?_⟩
  · rw [ResidueProtocol.swap_cost]
    simpa only [r,cast] using bound
  · intro x y
    rw [ResidueProtocol.swap_eval,ev]
    change (if decode x (fun i ↦ B (basis i) y) then _ else _) = _
    rw [hw]
    rcases hM x y with h|h <;> simp [B,h,Protocol.eval]

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

abbrev sectionMatrix {F : Type*} (M : Matrix X Y F) (P : Finset X) (Q : Finset Y) :=
  M.submatrix (Subtype.val : P → X) (Subtype.val : Q → Y)

def Works (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (b : ℕ) : Prop :=
  ∃ pr : Protocol P Q, pr.cost ≤ b ∧ ∀ x y, pr.eval x y = sectionMatrix M P Q x y

def side {D : Type*} [DecidableEq D] (P L : Finset D) (i : Bool) : Finset D :=
  if i then L else P \ L

omit [Fintype X] [Fintype Y] in
/-- The owners of the two inputs announce which side of the cut contains
their input and continue with the matching rectangle. -/
theorem split (M : Matrix X Y ℤ) (P L : Finset X) (Q S : Finset Y) (b : ℕ)
    (subs : ∀ i j, Works M (side P L i) (side Q S j) b) :
    Works M P Q (b+2) := by
  classical
  let tag (x : P) := decide (x.val ∈ L)
  let reply (_ : Bool) (y : Q) := decide (y.val ∈ S)
  have row (i : Bool) (x : RowCell tag i) : x.val.val ∈ side P L i := by
    have eqn := x.property
    cases i <;> simp_all [side,tag,x.val.property]
  have col (i j : Bool) (y : ColCell reply i j) : y.val.val ∈ side Q S j := by
    have eqn := y.property
    cases j <;> simp_all [side,reply,y.val.property]
  obtain ⟨pr,hp,ev⟩ := compose (sectionMatrix M P Q) tag reply 1 1 b (by decide) (by decide)
    (fun i j _ _ ↦ by
      obtain ⟨q,bound,correct⟩ := subs i j
      let left (x : RowCell tag i) : side P L i := ⟨x.val.val,row i x⟩
      let right (y : ColCell reply i j) : side Q S j := ⟨y.val.val,col i j y⟩
      exact ⟨q.restrict left right,by simpa only [Protocol.cost_restrict] using bound,
        fun x y ↦ (Protocol.eval_restrict ..).trans (correct (left x) (right y))⟩)
  exact ⟨pr,by omega,ev⟩

noncomputable abbrev rk (K : Type*) [Field K] (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) :=
  (sectionMatrix (M.map (Int.castRingHom K)) P Q).rank

/-- The cut may be selected afresh in every current rectangle. -/
def HasCuts (K : Type*) [Field K] (M : Matrix X Y ℤ) (w : ℕ) : Prop :=
  ∀ P Q, 3*w+1 < rk K M P Q → ∃ L : Finset X, ∃ S : Finset Y, ∀ i j,
    3*rk K M (side P L i) (side Q S j) ≤ 2*rk K M P Q+3*w

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem cheap (K : Type*) [Field K] (M : Matrix X Y ℤ) (hM : ∀ x y, M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (b : ℕ) (h : rk K M P Q+1 ≤ b) : Works M P Q b := by
  obtain ⟨pr,bound,ev⟩ := by_rank K (sectionMatrix M P Q) (fun x y ↦ hM x.val y.val)
  exact ⟨pr,bound.trans h,ev⟩

/-- At any stage an independently known protocol can finish a cell, even
when its rank is large. This also allows distinct terminal tests by cell. -/
def HasProgress (K : Type*) [Field K] (M : Matrix X Y ℤ) (w b : ℕ) : Prop :=
  ∀ P Q, 3*w+1 < rk K M P Q → Works M P Q b ∨
    ∃ L : Finset X, ∃ S : Finset Y, ∀ i j,
      3*rk K M (side P L i) (side Q S j) ≤ 2*rk K M P Q+3*w ∨
        Works M (side P L i) (side Q S j) b

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem increase (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y)
    {b c : ℕ} (h : Works M P Q b) (size : b ≤ c) : Works M P Q c := by
  obtain ⟨q,hq,hv⟩ := h
  exact ⟨q,hq.trans size,hv⟩

omit [Fintype X] [Fintype Y] in
/-- Two successive cuts halve the excess over 3w on every continuing path. -/
theorem recursive_with_stops (K : Type*) [Field K] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y=0 ∨ M x y=1) (w b : ℕ) (step : HasProgress K M w b) (d : ℕ) :
    ∀ P Q, rk K M P Q ≤ 3*w+2^d → Works M P Q (4*d+max (3*w+2) b) := by
  induction d with
  | zero =>
    intro P Q h
    exact cheap K M hM P Q _ (by norm_num at h ⊢; omega)
  | succ d ih =>
    have mid (P : Finset X) (Q : Finset Y) (h : 2*rk K M P Q ≤ 6*w+3*2^d) :
        Works M P Q (4*d+max (3*w+2) b+2) := by
      by_cases small : rk K M P Q ≤ 3*w+1
      · exact cheap K M hM P Q _ (by omega)
      rcases step P Q (by omega) with done | ⟨L,S,ch⟩
      · exact increase _ _ _ done (by omega)
      apply split M P L Q S
      intro i j
      rcases ch i j with hchild | done
      · exact ih _ _ (by omega)
      · exact increase _ _ _ done (by omega)
    intro P Q h
    by_cases small : rk K M P Q ≤ 3*w+1
    · exact cheap K M hM P Q _ (by omega)
    rcases step P Q (by omega) with done | ⟨L,S,ch⟩
    · exact increase _ _ _ done (by omega)
    rw [pow_succ] at h
    have out : Works M P Q (4*d+max (3*w+2) b+2+2) := by
      apply split M P L Q S
      intro i j
      rcases ch i j with hchild | done
      · exact mid _ _ (by omega)
      · exact increase _ _ _ done (by omega)
    convert out using 1; omega

omit [Fintype X] [Fintype Y] in
theorem recursive_protocol (K : Type*) [Field K] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y=0 ∨ M x y=1) (w : ℕ) (cut : HasCuts K M w) (d : ℕ) :
    ∀ P Q, rk K M P Q ≤ 3*w+2^d → Works M P Q (4*d+3*w+2) := by
  have progress : HasProgress K M w 0 := by
    intro P Q high
    obtain ⟨L,S,ch⟩ := cut P Q high
    exact Or.inr ⟨L,S,fun i j ↦ Or.inl (ch i j)⟩
  simpa only [Nat.max_zero,Nat.add_assoc] using recursive_with_stops K M hM w 0 progress d

def allEquiv (A : Type*) [Fintype A] : (Finset.univ : Finset A) ≃ A where
  toFun := Subtype.val
  invFun x := ⟨x,Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Public protocol on the original, unrestricted pair of input types. -/
theorem protocol (K : Type*) [Field K] (M : Matrix X Y ℤ) (hM : ∀ x y, M x y=0 ∨ M x y=1)
    (w d : ℕ) (cut : HasCuts K M w)
    (hr : (M.map (Int.castRingHom K)).rank ≤ 3*w+2^d) :
    ∃ pr : Protocol X Y, pr.cost ≤ 4*d+3*w+2 ∧ ∀ x y, pr.eval x y = M x y := by
  classical
  let eX : (Finset.univ : Finset X) ≃ X := allEquiv X
  let eY : (Finset.univ : Finset Y) ≃ Y := allEquiv Y
  have rank : rk K M Finset.univ Finset.univ = (M.map (Int.castRingHom K)).rank := by
    change ((M.map (Int.castRingHom K)).submatrix eX eY).rank = _
    exact Matrix.rank_submatrix _ eX eY
  obtain ⟨p,bound,ev⟩ := recursive_protocol K M hM w cut d Finset.univ Finset.univ (rank ▸ hr)
  refine ⟨p.restrict eX.symm eY.symm,by simpa only [Protocol.cost_restrict] using bound,?_⟩
  intro x y
  exact (Protocol.eval_restrict ..).trans (ev (eX.symm x) (eY.symm y))

end LogRank.RankCutProtocol
