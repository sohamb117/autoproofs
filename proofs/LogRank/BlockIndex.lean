import proofs.LogRank.XorCoverProtocol

/-! A symmetric direct sum of index matrices. Each block pairs the full
Boolean cube with its coordinate queries, in both directions. -/

namespace LogRank.BlockIndex

open Matrix LogRank.XorCoverProtocol LogRank.UniversalCompletion

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Side (n : ℕ) := Word n ⊕ Fin n
abbrev Input (b n : ℕ) := Fin b × Side n

def bit (K : Type*) [Zero K] [One K] (a : Bool) : K := if a then 1 else 0

def localEntry (K : Type*) [Zero K] [One K] {n : ℕ} : Matrix (Side n) (Side n) K
  | .inl w, .inr i | .inr i, .inl w => bit K (w i)
  | .inl _, .inl _ | .inr _, .inr _ => 0

def family (K : Type*) [Zero K] [One K] (b n : ℕ) : Matrix (Input b n) (Input b n) K :=
  fun x y ↦ if x.1 = y.1 then localEntry K x.2 y.2 else 0

theorem symmetric (K : Type*) [Zero K] [One K] (b n : ℕ) :
    (family K b n).transpose = family K b n := by
  ext ⟨i,s⟩ ⟨j,t⟩
  cases s <;> cases t <;> simp [family, Matrix.transpose_apply, localEntry, eq_comm]

theorem binary (b n : ℕ) (x y : Input b n) :
    family ℤ b n x y = 0 ∨ family ℤ b n x y = 1 := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  by_cases h : i = j <;> cases s <;> cases t <;> simp [family, h, localEntry, bit]

theorem cast_family (K : Type*) [Ring K] (b n : ℕ) :
    (family ℤ b n).map (Int.castRingHom K) = family K b n := by
  ext ⟨i,s⟩ ⟨j,t⟩
  by_cases h : i=j <;> cases s <;> cases t <;> simp [family,h,localEntry,bit,Matrix.map_apply]

/-- On both sides, the word inputs form a zero rectangle with at least half
the input labels on each side, even when both XOR orbits grow rapidly. -/
theorem large_zero_rectangle (b n : ℕ) :
    ∃ U : Finset (Input b n), U.card = b*2^n ∧ Fintype.card (Input b n) ≤ 2*U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, family ℤ b n x y = 0 := by
  classical
  let emb : Fin b × Word n ↪ Input b n :=
    ⟨fun x ↦ (x.1,.inl x.2), fun x y h ↦
      Prod.ext (congrArg (fun z : Input b n ↦ z.1) h) (Sum.inl.inj (congrArg (fun z : Input b n ↦ z.2) h))⟩
  let U := Finset.univ.map emb
  have size : U.card = b*2^n := by simp [U, Word, Fintype.card_prod, Fintype.card_fun]
  refine ⟨U,size,?_,?_⟩
  · rw [size]
    simp only [Input, Side, Word, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have h : n ≤ 2^n := Nat.lt_two_pow_self.le
    calc b*(2^n+n) ≤ b*(2^n+2^n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
         _ = _ := by ring
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
    simp [family, emb, localEntry]

/-- Every word gives a distinct local row, detected by its coordinate columns. -/
theorem local_rows_lower (n : ℕ) : 2^n ≤ (rows (@localEntry ℤ _ _ n)).card := by
  classical
  let L := @localEntry ℤ _ _ n
  let put (w : Word n) : rows L := ⟨rowBits L (.inl w), (mem_rows L _).mpr ⟨.inl w,rfl⟩⟩
  have hi : Function.Injective put := by
    intro u v huv
    funext i
    have eqn := congrArg (fun a : rows L ↦ a.val (.inr i)) huv
    change ((bit ℤ (u i) : ℤ) : Bit) = ((bit ℤ (v i) : ℤ) : Bit) at eqn
    cases a : u i <;> cases b : v i <;> simp_all [bit]
  simpa [Word, Fintype.card_fun] using Fintype.card_le_of_injective put hi

theorem zero_local_row (n : ℕ) : 0 ∈ rows (@localEntry ℤ _ _ n) := by
  apply (mem_rows _ _).mpr
  refine ⟨.inl (fun _ ↦ false), ?_⟩
  funext j
  cases j <;> simp [rowBits, localEntry, bit]

private def coordinate {b n : ℕ} (x : Input b n) : Option (Fin b × Fin n) :=
  match x.2 with
  | .inl _ => none
  | .inr i => some (x.1,i)

private def answer {b n : ℕ} (x : Input b n) (c : Option (Fin b × Fin n)) : Bool :=
  match x.2, c with
  | .inl w, some (j,i) => decide (x.1 = j) && w i
  | _, _ => false

/-- The party holding a coordinate transmits its block and its local coordinate.
One additional bit announces the output. The initial type bit identifies the sender. -/
theorem short_protocol (b n d : ℕ) (hd : b*n+1 ≤ 2^d) :
    ∃ p : Protocol (Input b n) (Input b n), p.cost ≤ d+2 ∧
      ∀ x y, p.eval x y = family ℤ b n x y := by
  let next (c : Option (Fin b × Fin n)) : Protocol (Input b n) (Input b n) :=
    .bob (fun y ↦ answer y c) (.leaf 1) (.leaf 0)
  obtain ⟨q,hq,he⟩ := announce d 1 (by simpa [Fintype.card_prod] using hd)
    (@coordinate b n) next (fun _ ↦ by rfl)
  have eval_q (x y : Input b n) : q.eval x y = bit ℤ (answer y (coordinate x)) := by
    rw [he]
    rfl
  let p : Protocol (Input b n) (Input b n) :=
    .alice (fun x ↦ x.2.isRight) q (LogRank.ResidueProtocol.swap q)
  refine ⟨p, ?_, ?_⟩
  · simp [p, Protocol.cost, LogRank.ResidueProtocol.swap_cost]
    omega
  · intro x y
    change (if x.2.isRight then q.eval x y else (LogRank.ResidueProtocol.swap q).eval x y) = _
    rw [LogRank.ResidueProtocol.swap_eval, eval_q, eval_q]
    rcases x with ⟨i,s⟩
    rcases y with ⟨j,t⟩
    cases s <;> cases t <;> by_cases e : i=j <;>
      simp only [Sum.isRight, Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, family,
        localEntry, coordinate, answer, bit, Bool.and_eq_true, decide_eq_true_eq]
    all_goals first | subst j <;> simp | simp [e, Ne.symm e]

end LogRank.BlockIndex
