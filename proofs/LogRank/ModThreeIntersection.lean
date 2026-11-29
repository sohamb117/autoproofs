import Mathlib.Data.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! A rectangular Boolean matrix records all three residues of the size of
the intersection of two subsets. -/

namespace LogRank.ModThreeIntersection

open Matrix

def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

instance wordFintype (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Bool × Word n))

theorem card_word (n : ℕ) : Fintype.card (Word n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × Word n) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, mul_comm]

def emptyWord : (n : ℕ) → Word n
  | 0 => ()
  | n+1 => (false, emptyWord n)

def residue : (n : ℕ) → Word n → Word n → Fin 3
  | 0, _, _ => 0
  | n+1, (a,x), (b,y) => residue n x y + if a && b then 1 else 0

theorem residue_empty (n : ℕ) (y : Word n) : residue n (emptyWord n) y = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases y with ⟨b,y⟩
    simpa [emptyWord, residue] using ih y

def hits (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Word n × Fin 3) (Word n) R :=
  Matrix.of (fun x y ↦ if residue n x.1 y = x.2 then 1 else 0)

def weight {R : Type*} [AddCommMonoid R] (n : ℕ) (x : Word n) (c : Word n → R) (j : Fin 3) : R :=
  ∑ y, if residue n x y = j then c y else 0

theorem sum_weight {R : Type*} [AddCommMonoid R] (n : ℕ) (x : Word n) (c : Word n → R) :
    ∑ j, weight n x c j = ∑ y, c y := by
  simp only [weight]
  rw [Finset.sum_comm]
  simp

theorem weight_empty {R : Type*} [AddCommMonoid R] (n : ℕ) (c : Word n → R) (j : Fin 3) :
    weight n (emptyWord n) c j = if 0 = j then ∑ y, c y else 0 := by
  by_cases h : 0 = j <;> simp [weight, residue_empty, h]

theorem weight_false {R : Type*} [AddCommMonoid R] (n : ℕ) (x : Word n) (c : Word (n+1) → R)
    (j : Fin 3) : weight (n+1) (false,x) c j =
      weight n x (fun y ↦ c (true,y)) j + weight n x (fun y ↦ c (false,y)) j := by
  change (∑ y : Bool × Word n, if residue (n+1) (false,x) y = j then c y else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [residue, weight]

theorem weight_true {R : Type*} [AddCommMonoid R] (n : ℕ) (x : Word n) (c : Word (n+1) → R)
    (j : Fin 3) : weight (n+1) (true,x) c j =
      weight n x (fun y ↦ c (true,y)) (j-1) + weight n x (fun y ↦ c (false,y)) j := by
  change (∑ y : Bool × Word n, if residue (n+1) (true,x) y = j then c y else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [residue, weight, eq_sub_iff_add_eq]

theorem weight_injective {K : Type*} [Field K] (hchar : (3 : K) ≠ 0) (n : ℕ) (c : Word n → K)
    (h : ∀ x j, weight n x c j = 0) : c = 0 := by
  induction n with
  | zero =>
    funext y
    cases y
    specialize h () 0
    simpa [weight, residue, Word] using h
  | succ n ih =>
    let yes : Word n → K := fun y ↦ c (true,y)
    let no : Word n → K := fun y ↦ c (false,y)
    have rot (x : Word n) (j : Fin 3) : weight n x yes j = weight n x yes (j-1) := by
      have ha := h (false,x) j
      have hb := h (true,x) j
      rw [weight_false] at ha
      rw [weight_true] at hb
      exact add_right_cancel (ha.trans hb.symm)
    have const (x : Word n) (j : Fin 3) : weight n x yes j = weight n x yes 0 := by
      fin_cases j
      · rfl
      · exact rot x 1
      · exact (rot x 2).trans (rot x 1)
    have zeroTotal : ∑ y, yes y = 0 := by
      have := const (emptyWord n) 1
      simpa [weight_empty] using this.symm
    have hy (x : Word n) (j : Fin 3) : weight n x yes j = 0 := by
      have t := sum_weight n x yes
      simp only [zeroTotal, Fin.sum_univ_three, const] at t
      rw [const]
      apply (mul_eq_zero.mp (show (3:K)*weight n x yes 0=0 by linear_combination t)).resolve_left hchar
    have hn (x : Word n) (j : Fin 3) : weight n x no j = 0 := by
      have e := h (false,x) j
      change weight (n+1) (false,x) c j = 0 at e
      rw [weight_false] at e
      change weight n x yes j + weight n x no j = 0 at e
      simpa [hy] using e
    have hy' := ih yes hy
    have hn' := ih no hn
    funext z
    rcases z with ⟨b,y⟩
    cases b
    · exact congrFun hn' y
    · exact congrFun hy' y

theorem full_rank {K : Type*} [Field K] (hchar : (3 : K) ≠ 0) (n : ℕ) :
    (hits K n).rank = 2^n := by
  have ker : LinearMap.ker (hits K n).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    apply weight_injective hchar
    intro x j
    have e := congrFun hc (x,j)
    simpa [weight, hits, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ite_mul] using e
  have e := (hits K n).mulVecLin.finrank_range_add_finrank_ker
  rw [ker, finrank_bot, add_zero, Module.finrank_pi, card_word] at e
  exact e


/-- Read a coordinate of a recursively represented subset. -/
def coord : (n : ℕ) → Word n → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n+1, (a,x), i => Fin.cases a (coord n x) i

private def digit (b : Bool) : ZMod 3 := if b then 1 else 0

theorem residue_dot (n : ℕ) (x y : Word n) :
    ZMod.finEquiv 3 (residue n x y) =
      ∑ i, digit (coord n x i) * digit (coord n y i) := by
  induction n with
  | zero => simp [residue]
  | succ n ih =>
    rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    rw [Fin.sum_univ_succ]
    cases a <;> cases b <;> simp [coord, residue, digit, ih, add_comm]

private theorem indicator_formula (a b : Fin 3) :
    (if a = b then 1 else 0 : ZMod 3) = 1 - (ZMod.finEquiv 3 a - ZMod.finEquiv 3 b)^2 := by
  fin_cases a <;> fin_cases b <;> decide

/-- The row dependence in characteristic three factors through quadratic monomials. -/
theorem ternary_rank_upper (n : ℕ) : (hits (ZMod 3) n).rank ≤ 1 + (n+1)^2 := by
  let I := Option (Fin n)
  let T := Option (I × I)
  let a (x : Word n × Fin 3) : I → ZMod 3
    | none => -(ZMod.finEquiv 3 x.2)
    | some i => digit (coord n x.1 i)
  let b (y : Word n) : I → ZMod 3
    | none => 1
    | some i => digit (coord n y i)
  let U : Matrix (Word n × Fin 3) T (ZMod 3) := fun x t ↦
    match t with | none => 1 | some (i,j) => -(a x i * a x j)
  let V : Matrix T (Word n) (ZMod 3) := fun t y ↦
    match t with | none => 1 | some (i,j) => b y i * b y j
  have lin (x : Word n × Fin 3) (y : Word n) : (∑ i : I, a x i * b y i) =
      ZMod.finEquiv 3 (residue n x.1 y) - ZMod.finEquiv 3 x.2 := by
    change (∑ i : Option (Fin n), a x i * b y i) = _
    rw [Fintype.sum_option, residue_dot]
    simp [a, b, sub_eq_add_neg, add_comm]
  have sq (x : Word n × Fin 3) (y : Word n) : (∑ i : I, a x i * b y i)^2 =
      ∑ i : I, ∑ j : I, (a x i * a x j) * (b y i * b y j) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have fac : hits (ZMod 3) n = U * V := by
    ext x y
    change (if residue n x.1 y = x.2 then 1 else 0 : ZMod 3) = ∑ t : Option (I×I), U x t * V t y
    rw [indicator_formula, ← lin, sq, Fintype.sum_option (fun t : Option (I×I) ↦ U x t * V t y),
      Fintype.sum_prod_type (fun p : I×I ↦ U x (some p) * V (some p) y)]
    simp [U, V, neg_mul, sub_eq_add_neg, Finset.sum_neg_distrib]
  have h := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rw [← fac] at h
  simpa [T, I, Fintype.card_option, Fintype.card_prod, pow_two, Nat.add_comm] using h

theorem binary_hits (n : ℕ) (x : Word n × Fin 3) (y : Word n) :
    hits ℤ n x y = 0 ∨ hits ℤ n x y = 1 := by
  by_cases h : residue n x.1 y = x.2 <;> simp [hits, h]

theorem cast_hits (K : Type*) [Field K] (n : ℕ) : (hits ℤ n).map (Int.castRingHom K) = hits K n := by
  ext x y
  by_cases h : residue n x.1 y = x.2 <;> simp [hits, Matrix.map_apply, h]

end LogRank.ModThreeIntersection
