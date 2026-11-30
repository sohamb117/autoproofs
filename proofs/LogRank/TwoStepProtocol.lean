import proofs.LogRank.TwoStepLookup

/-! Rank and public deterministic communication bounds for two-stage lookup. -/

namespace LogRank.TwoStepLookup

open Matrix LogRank.XorCoverProtocol LogRank.UniversalCompletion LogRank.ResidueProtocol

variable {I J Q R V : Type*}

private theorem rank_on_rows {X : Type*} [Fintype X] [Fintype R] [Fintype J]
    [Fintype Q] [Fintype V] (K : Type*) [Field K] (a : I → Row R) (b : V → Row Q)
    (pick : X → Alice I J Q) :
    ((table K a b).submatrix pick id).rank ≤ Fintype.card R + Fintype.card J*Fintype.card Q := by
  classical
  let P : Matrix X (R ⊕ (J × Q)) K
    | x, .inl r => CodedLookup.readBit K (a (pick x).1 r)
    | x, .inr (j,q) => if (pick x).2 j = q then 1 else 0
  let D : Matrix (R ⊕ (J × Q)) (Bob R J V) K
    | .inl r, .inl s => if r=s then 1 else 0
    | .inr (j,q), .inr (l,v) => if j=l then CodedLookup.readBit K (b v q) else 0
    | _, _ => 0
  have eqn : (table K a b).submatrix pick id = P*D := by
    ext x y
    cases y with
    | inl r =>
      simp [P,D,table,Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,mul_ite]
    | inr jv =>
      obtain ⟨j,v⟩ := jv
      simp [P,D,table,Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
        mul_ite, ite_mul, Finset.sum_ite_irrel]
  rw [eqn]
  simpa [Fintype.card_sum,Fintype.card_prod] using
    (Matrix.rank_mul_le_left P D).trans (Matrix.rank_le_card_width P)

/-- Factor through the first lookup positions and the pairs (second query, answer). -/
theorem rank_upper [Fintype I] [Fintype R] [Fintype J] [Fintype Q] [Fintype V]
    [DecidableEq J] (K : Type*) [Field K] (a : I → Row R) (b : V → Row Q) :
    (table K a b : Matrix (Alice I J Q) (Bob R J V) K).rank ≤
      Fintype.card R + Fintype.card J*Fintype.card Q := by
  exact rank_on_rows K a b (id : Alice I J Q → _)

theorem restricted_rank_upper [Fintype R] [Fintype J] [Fintype Q] [Fintype V]
    (K : Type*) [Field K] (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q)) :
    (restricted K a b A).rank ≤ Fintype.card R + Fintype.card J*Fintype.card Q :=
  rank_on_rows K a b (Subtype.val : A → _)

/-- Bob sends the lookup position. For a second-stage query Alice returns its
answer, after which Bob announces the bit. -/
theorem short_protocol [Fintype R] [Fintype J] [Fintype Q]
    (a : I → Row R) (b : V → Row Q) (d e : ℕ)
    (hd : Fintype.card R + Fintype.card J ≤ 2^d) (he : Fintype.card Q ≤ 2^e) :
    ∃ p : Protocol (Alice I J Q) (Bob R J V), p.cost ≤ d+e+1 ∧
      ∀ x y, p.eval x y = table ℤ a b x y := by
  classical
  let finish (q : Q) : Protocol (Alice I J Q) (Bob R J V) :=
    .bob (fun | .inl _ => false | .inr (_,v) => decide (b v q ≠ 0)) (.leaf 1) (.leaf 0)
  have sub (j : J) : ∃ p : Protocol (Alice I J Q) (Bob R J V), p.cost ≤ e+1 ∧
      ∀ x y, p.eval x y = (finish (x.2 j)).eval x y :=
    announce e 1 he (fun x ↦ x.2 j) finish (fun _ ↦ by rfl)
  choose subp cost eval using sub
  let tag : Bob R J V → R ⊕ J
    | .inl r => .inl r
    | .inr (j,_) => .inr j
  let part : R ⊕ J → Protocol (Alice I J Q) (Bob R J V)
    | .inl r => .alice (fun x ↦ decide (a x.1 r ≠ 0)) (.leaf 1) (.leaf 0)
    | .inr j => subp j
  have bound (z : R ⊕ J) : (swap (part z)).cost ≤ e+1 := by
    rw [swap_cost]
    cases z with
    | inl r => simp [part,Protocol.cost]
    | inr j => exact cost j
  obtain ⟨p,hp,ep⟩ := announce d (e+1) (by simpa using hd) tag (fun z ↦ swap (part z)) bound
  refine ⟨swap p,by rw [swap_cost]; omega,?_⟩
  intro x y
  rw [swap_eval,ep,swap_eval]
  cases y with
  | inl r => simp [tag,part,table,Protocol.eval,CodedLookup.readBit,ite_not]
  | inr jv =>
    obtain ⟨j,v⟩ := jv
    change (subp j).eval x (.inr (j,v)) = _
    rw [eval]
    simp [finish,Protocol.eval,table,CodedLookup.readBit,ite_not]

/-- A full second-stage position retains a nonzero entry whenever singleton
and empty sums of the column code are distinct. -/
theorem restricted_rank_pos [Fintype R] [Fintype J] [Fintype V]
    (K : Type*) [Field K] (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q))
    (j : J) (hits : ∀ q : Q, ∃ x ∈ A, x.2 j = q) (h : ℕ) (hh : 0<h)
    (hb : ShortSumInjective b h) (v : V) : 0 < (restricted K a b A).rank := by
  classical
  have nz : b v ≠ 0 := by
    intro zero
    have eqn := hb {v} ∅ (by simpa using hh) (by simp) (by simp [zero])
    simp at eqn
  obtain ⟨q,hq⟩ : ∃ q, b v q ≠ 0 := by
    by_contra! allzero
    exact nz (funext allzero)
  obtain ⟨x,hx,eqx⟩ := hits q
  let M := restricted K a b A
  have entry : M ⟨x,hx⟩ (.inr (j,v)) = 1 := by
    change CodedLookup.readBit K (b v (x.2 j)) = 1
    simp [eqx,hq,CodedLookup.readBit]
  apply Nat.pos_iff_ne_zero.mpr
  change M.rank ≠ 0
  rw [M.rank_eq_finrank_span_row]
  intro hr
  have empty := Submodule.finrank_eq_zero.mp hr
  have rwmem : M.row ⟨x,hx⟩ ∈ Submodule.span K (Set.range M.row) :=
    Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  rw [empty,Submodule.mem_bot] at rwmem
  exact one_ne_zero (entry.symm.trans (congrFun rwmem (.inr (j,v))))

end LogRank.TwoStepLookup
