import proofs.LogRank.CodedLookup

/-! Two-stage lookup with a word on Alice's side and a separate family of
words on Bob's side. Restrictions keep an arbitrary selection of Alice's inputs. -/

namespace LogRank.TwoStepLookup

open Matrix LogRank.XorCoverProtocol
open scoped Pointwise

abbrev Alice (I J Q : Type*) := I × (J → Q)
abbrev Bob (R J V : Type*) := R ⊕ (J × V)

variable {I J Q R V : Type*}

def table (K : Type*) [Zero K] [One K] (a : I → Row R) (b : V → Row Q) :
    Matrix (Alice I J Q) (Bob R J V) K
  | x, .inl r => CodedLookup.readBit K (a x.1 r)
  | x, .inr (j,v) => CodedLookup.readBit K (b v (x.2 j))

def restricted (K : Type*) [Zero K] [One K] (a : I → Row R) (b : V → Row Q)
    (A : Finset (Alice I J Q)) : Matrix A (Bob R J V) K :=
  (table K a b).submatrix Subtype.val id

noncomputable def wordIndices (A : Finset (Alice I J Q)) : Finset I := by
  classical
  exact A.image Prod.fst

theorem word_representatives (A : Finset (Alice I J Q)) :
    ∃ rep : wordIndices A → A, ∀ i, (rep i).val.1 = i.val := by
  classical
  have rep (i : wordIndices A) : ∃ x : A, x.val.1 = i.val := by
    have hi := i.property
    unfold wordIndices at hi
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp hi
    exact ⟨⟨x,hx⟩,e⟩
  exact Classical.axiomOfChoice rep

private theorem readBit_cast (z : Bit) : ((CodedLookup.readBit ℤ z : ℤ) : Bit) = z := by
  fin_cases z <;> decide

theorem binary (a : I → Row R) (b : V → Row Q) (x : Alice I J Q) (y : Bob R J V) :
    table ℤ a b x y = 0 ∨ table ℤ a b x y = 1 := by
  rcases y with r|⟨j,v⟩ <;> simp [table, CodedLookup.readBit] <;> exact Classical.em _

private theorem short_on_subtype {D : Type*} [AddCommMonoid D] (c : I → D) (h : ℕ)
    (hc : ShortSumInjective c h) (S : Finset I) :
    ShortSumInjective (fun i : S ↦ c i.val) h := by
  intro U T hU hT eqn
  let e : S ↪ I := Function.Embedding.subtype _
  apply Finset.map_injective e
  apply hc (U.map e) (T.map e) (by simpa using hU) (by simpa using hT)
  simpa only [Finset.sum_map] using eqn

/-- One row for each surviving word index suffices to retain its entire
short-sum code, by inspecting only columns of the first lookup. -/
theorem row_short_code (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q))
    (h : ℕ) (ha : ShortSumInjective a h) :
    ∃ f : wordIndices A → Row (Bob R J V), ShortSumInjective f h ∧
      ∀ i, f i ∈ rows (restricted ℤ a b A) := by
  obtain ⟨rep,hrep⟩ := word_representatives A
  let f (i : wordIndices A) := rowBits (restricted ℤ a b A) (rep i)
  have value (i : wordIndices A) (r : R) : f i (.inl r) = a i.val r := by
    change ((CodedLookup.readBit ℤ (a (rep i).val.1 r) : ℤ) : Bit) = _
    rw [hrep,readBit_cast]
  refine ⟨f,?_,fun i ↦ (mem_rows _ _).mpr ⟨rep i,rfl⟩⟩
  intro U T hU hT eqn
  apply short_on_subtype a h ha (wordIndices A) U T hU hT
  funext r
  simpa only [Finset.sum_apply,value] using congrFun eqn (.inl r)

variable [Fintype R] [Fintype J] [Fintype V]

/-- If Alice's surviving rows realize every answer to query j, the columns
(j,v) retain the original short-sum code on all words v. -/
theorem column_short_code (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q))
    (j : J) (hits : ∀ q : Q, ∃ x ∈ A, x.2 j = q) (h : ℕ) (hb : ShortSumInjective b h) :
    ∃ f : V → Row A, ShortSumInjective f h ∧
      ∀ v, f v ∈ rows (restricted ℤ a b A).transpose := by
  let f (v : V) := rowBits (restricted ℤ a b A).transpose (.inr (j,v))
  have value (v : V) (x : A) : f v x = b v (x.val.2 j) := readBit_cast _
  refine ⟨f,?_,fun v ↦ (mem_rows _ _).mpr ⟨.inr (j,v),rfl⟩⟩
  intro U T hU hT eqn
  apply hb U T hU hT
  funext q
  obtain ⟨x,hx,he⟩ := hits q
  have ev := congrFun eqn (⟨x,hx⟩ : A)
  simpa only [Finset.sum_apply,value,he] using ev

theorem row_doubling_lower (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q))
    (h t L : ℕ) (ha : ShortSumInjective a h) (ht : 2*t ≤ h)
    (hL : 2*t*L ≤ (wordIndices A).card) :
    let P := rows (restricted ℤ a b A)
    L^(2*t) ≤ ((t • insert 0 P) + (t • insert 0 P)).card := by
  classical
  obtain ⟨f,hf,mem⟩ := row_short_code a b A h ha
  refine hereditary_doubling_lower f hf Finset.univ _ ?_ t L ht (by simpa using hL)
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact mem i

theorem column_doubling_lower (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q))
    (j : J) (hits : ∀ q : Q, ∃ x ∈ A, x.2 j = q) (h t L : ℕ)
    (hb : ShortSumInjective b h) (ht : 2*t ≤ h) (hL : 2*t*L ≤ Fintype.card V) :
    let P := rows (restricted ℤ a b A).transpose
    L^(2*t) ≤ ((t • insert 0 P) + (t • insert 0 P)).card := by
  classical
  obtain ⟨f,hf,mem⟩ := column_short_code a b A j hits h hb
  refine hereditary_doubling_lower f hf Finset.univ _ ?_ t L ht (by simpa using hL)
  intro p hp
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
  exact mem v

theorem rows_le_labels {X Y : Type*} [Fintype X] (M : Matrix X Y ℤ) :
    (rows M).card ≤ Fintype.card X := by
  let f (x : X) : rows M := ⟨rowBits M x, (mem_rows M _).mpr ⟨x,rfl⟩⟩
  have onto : Function.Surjective f := by
    intro p
    obtain ⟨x,h⟩ := (mem_rows M _).mp p.property
    exact ⟨x,Subtype.ext h⟩
  simpa using Fintype.card_le_of_surjective f onto

theorem profile_upper (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q)) :
    (rows (restricted ℤ a b A)).card ≤ A.card ∧
      (rows (restricted ℤ a b A).transpose).card ≤ Fintype.card (Bob R J V) := by
  exact ⟨by simpa using rows_le_labels (restricted ℤ a b A),
    rows_le_labels (restricted ℤ a b A).transpose⟩

end LogRank.TwoStepLookup
