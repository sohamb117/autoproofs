import proofs.LogRank.CodedLookup

/-! Symmetrization by XOR of two crossed copies of a binary matrix. Zero
padding supplies a distinguished input on each side. -/

namespace LogRank.SymmetricLookup

open Matrix LogRank.XorCoverProtocol LogRank.UniversalCompletion LogRank.ResidueProtocol

variable {X Y : Type*}

def pad {K : Type*} [Zero K] (M : Matrix X Y K) : Matrix (Option X) (Option Y) K
  | some x, some y => M x y
  | _, _ => 0

abbrev Vertex (X Y : Type*) := Option X × Option Y

def pair (M : Matrix X Y ℤ) : Matrix (Vertex X Y) (Vertex X Y) ℤ := fun z w ↦
  CodedLookup.readBit ℤ (rowBits (pad M) z.1 w.2 + rowBits (pad M) w.1 z.2)

@[simp] theorem pad_some {K : Type*} [Zero K] (M : Matrix X Y K) (x : X) (y : Y) :
    pad M (some x) (some y) = M x y := rfl

@[simp] theorem pad_none_left {K : Type*} [Zero K] (M : Matrix X Y K) (y : Option Y) :
    pad M none y = 0 := by cases y <;> rfl

@[simp] theorem pad_none_right {K : Type*} [Zero K] (M : Matrix X Y K) (x : Option X) :
    pad M x none = 0 := by cases x <;> rfl

theorem pair_bits (M : Matrix X Y ℤ) (z w : Vertex X Y) :
    rowBits (pair M) z w = rowBits (pad M) z.1 w.2 + rowBits (pad M) w.1 z.2 := by
  change ((CodedLookup.readBit ℤ _ : ℤ) : Bit) = _
  generalize rowBits (pad M) z.1 w.2 + rowBits (pad M) w.1 z.2 = b
  fin_cases b <;> decide

theorem symmetric (M : Matrix X Y ℤ) : (pair M).transpose = pair M := by
  ext z w
  exact congrArg (CodedLookup.readBit ℤ) (add_comm _ _)

theorem binary (M : Matrix X Y ℤ) (z w : Vertex X Y) : pair M z w = 0 ∨ pair M z w = 1 := by
  simp [pair,CodedLookup.readBit]
  exact Classical.em _

private def liftProtocol : Protocol X Y → Protocol (Option X) (Option Y)
  | .leaf n => .leaf n
  | .alice q l r => .alice (fun x ↦ x.elim false q) (liftProtocol l) (liftProtocol r)
  | .bob q l r => .bob (fun y ↦ y.elim false q) (liftProtocol l) (liftProtocol r)

private theorem lift_cost (p : Protocol X Y) : (liftProtocol p).cost = p.cost := by
  induction p <;> simp_all [liftProtocol,Protocol.cost]

private theorem lift_eval (p : Protocol X Y) (x : X) (y : Y) :
    (liftProtocol p).eval (some x) (some y) = p.eval x y := by
  induction p <;> simp_all [liftProtocol,Protocol.eval]

theorem pad_protocol (M : Matrix X Y ℤ) (p : Protocol X Y) (hp : ∀ x y, p.eval x y = M x y) :
    ∃ q : Protocol (Option X) (Option Y), q.cost ≤ p.cost+2 ∧ ∀ x y, q.eval x y = pad M x y := by
  let q := Protocol.alice Option.isSome (.bob Option.isSome (liftProtocol p) (.leaf 0)) (.leaf 0)
  refine ⟨q,by simp [q,Protocol.cost,lift_cost],?_⟩
  rintro (_|x) (_|y) <;> simp [q,Protocol.eval,pad,lift_eval,hp]

private def replaceLeaves {A B : Type*} (f : ℤ → Protocol A B) : Protocol A B → Protocol A B
  | .leaf n => f n
  | .alice q l r => .alice q (replaceLeaves f l) (replaceLeaves f r)
  | .bob q l r => .bob q (replaceLeaves f l) (replaceLeaves f r)

private theorem replace_eval {A B : Type*} (f : ℤ → Protocol A B) (p : Protocol A B) (x : A) (y : B) :
    (replaceLeaves f p).eval x y = (f (p.eval x y)).eval x y := by
  induction p with
  | leaf n => rfl
  | alice q l r il ir => cases e : q x <;> simp [replaceLeaves,Protocol.eval,e,il,ir]
  | bob q l r il ir => cases e : q y <;> simp [replaceLeaves,Protocol.eval,e,il,ir]

private theorem replace_cost {A B : Type*} (f : ℤ → Protocol A B) (p : Protocol A B) (n : ℕ)
    (hf : ∀ z, (f z).cost ≤ n) : (replaceLeaves f p).cost ≤ p.cost+n := by
  induction p with
  | leaf z => simpa [replaceLeaves,Protocol.cost] using hf z
  | alice q l r il ir | bob q l r il ir => simp only [replaceLeaves,Protocol.cost]; omega

/-- Each crossed copy of the padded protocol costs at most the original
depth plus two. Combining its two public outputs uses no further bit. -/
theorem pair_protocol (M : Matrix X Y ℤ) (p : Protocol X Y) (hp : ∀ x y, p.eval x y = M x y) :
    ∃ q : Protocol (Vertex X Y) (Vertex X Y), q.cost ≤ 2*(p.cost+2) ∧
      ∀ z w, q.eval z w = pair M z w := by
  obtain ⟨q,hq,eqn⟩ := pad_protocol M p hp
  let left : Protocol (Vertex X Y) (Vertex X Y) := q.restrict Prod.fst Prod.snd
  let right : Protocol (Vertex X Y) (Vertex X Y) := (swap q).restrict Prod.snd Prod.fst
  let output (u v : ℤ) : Protocol (Vertex X Y) (Vertex X Y) :=
    .leaf (CodedLookup.readBit ℤ ((u:Bit)+(v:Bit)))
  let next (u : ℤ) := replaceLeaves (output u) right
  have bound (u : ℤ) : (next u).cost ≤ q.cost := by
    simpa [next,right,Protocol.cost_restrict,swap_cost] using
      replace_cost (output u) right 0 (fun _ ↦ by rfl)
  refine ⟨replaceLeaves next left,?_,?_⟩
  · have c := replace_cost next left q.cost bound
    apply c.trans
    simp only [left,Protocol.cost_restrict]
    omega
  · intro z w
    simp [replace_eval,next,output,left,right,Protocol.eval_restrict,swap_eval,Protocol.eval,eqn,pair,rowBits]

private theorem binary_pad (M : Matrix X Y ℤ) (hM : ∀ x y, M x y = 0 ∨ M x y = 1)
    (x : Option X) (y : Option Y) : pad M x y = 0 ∨ pad M x y = 1 := by
  cases x <;> cases y <;> first | exact Or.inl rfl | exact hM _ _

private theorem xor_polynomial (K : Type*) [Field K] (u v : ℤ)
    (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) :
    (CodedLookup.readBit ℤ ((u:Bit)+(v:Bit)) : K) =
      (u:K) + (v:K) + ((u:K)*(v:K))*(-2) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    norm_num [CodedLookup.readBit]
  decide

private theorem padded_factors [Fintype X] [Fintype Y] (K : Type*) [Field K] (M : Matrix X Y ℤ) :
    let r := (M.map (Int.castRingHom K)).rank
    ∃ (a : Option X → Fin r → K) (b : Option Y → Fin r → K),
      ∀ x y, (∑ i, a x i * b y i) = (pad M x y : K) := by
  classical
  let D := M.map (Int.castRingHom K)
  let W := Submodule.span K (Set.range D.col)
  let B := Module.finBasisOfFinrankEq K W D.rank_eq_finrank_span_cols.symm
  let col (y : Y) : W := ⟨D.col y,Submodule.subset_span ⟨y,rfl⟩⟩
  let a (x : Option X) (i : Fin D.rank) := x.elim 0 (fun x ↦ (B i).val x)
  let b (y : Option Y) (i : Fin D.rank) := y.elim 0 (fun y ↦ B.repr (col y) i)
  refine ⟨a,b,?_⟩
  rintro (_|x) (_|y)
  · simp [a,b,pad]
  · simp [a,b,pad]
  · simp [a,b,pad]
  · have e := congrArg (fun v : W ↦ v.val x) (B.sum_repr (col y))
    simpa [a,b,col,D,pad,Finset.sum_apply,mul_comm] using e

private theorem cross_product {K T : Type*} [Field K] [Fintype T] (a b c d : T → K) :
    (∑ i, ∑ j, (a i*b j) * (c i*d j*(-2))) =
      ((∑ i, a i*c i) * (∑ j, b j*d j))*(-2) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The crossed XOR has rank at most 2r+r², even on arbitrary row and column
restrictions. The bound holds in every field for the original Boolean table. -/
theorem pair_rank_on {S T : Type*} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]
    (K : Type*) [Field K] (M : Matrix X Y ℤ) (hM : ∀ x y, M x y = 0 ∨ M x y = 1)
    (pick : S → Vertex X Y) (choose : T → Vertex X Y) :
    let r := (M.map (Int.castRingHom K)).rank
    (((pair M).map (Int.castRingHom K)).submatrix pick choose).rank ≤ 2*r+r^2 := by
  classical
  let r := (M.map (Int.castRingHom K)).rank
  obtain ⟨a,b,factor⟩ := padded_factors K M
  let Slot := (Fin r ⊕ Fin r) ⊕ (Fin r × Fin r)
  let L : Matrix S Slot K
    | x,.inl (.inl i) => a (pick x).1 i
    | x,.inl (.inr j) => b (pick x).2 j
    | x,.inr (i,j) => a (pick x).1 i * b (pick x).2 j
  let R : Matrix Slot T K
    | .inl (.inl i),y => b (choose y).2 i
    | .inl (.inr j),y => a (choose y).1 j
    | .inr (i,j),y => b (choose y).2 i * a (choose y).1 j * (-2)
  have reverse (x y) : (∑ j, b y j * a x j) = (pad M x y : K) := by
    simpa only [mul_comm] using factor x y
  have eqn : ((pair M).map (Int.castRingHom K)).submatrix pick choose = L*R := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Matrix.mul_apply]
    change (CodedLookup.readBit ℤ (((pad M (pick x).1 (choose y).2 : ℤ) : Bit) +
      ((pad M (choose y).1 (pick x).2 : ℤ) : Bit)) : K) = ∑ z, L x z * R z y
    rw [xor_polynomial K _ _ (binary_pad M hM _ _) (binary_pad M hM _ _)]
    simp only [Slot,Fintype.sum_sum_type,Fintype.sum_prod_type,L,R,cross_product]
    rw [factor _ _,reverse _ _]
  rw [eqn]
  have e := (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  simpa [Slot,Fintype.card_sum,Fintype.card_prod,two_mul,pow_two,r] using e

theorem pair_rank [Fintype X] [Fintype Y] (K : Type*) [Field K] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) :
    let r := (M.map (Int.castRingHom K)).rank
    ((pair M).map (Int.castRingHom K)).rank ≤ 2*r+r^2 :=
  pair_rank_on K M hM id id

end LogRank.SymmetricLookup
