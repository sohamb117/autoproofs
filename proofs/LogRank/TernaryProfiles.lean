import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-! Fourier energy for binary-valued dot products over the ternary field.
The Fourier coefficients use integer coordinates in the basis 1, ω, with
ω² + ω + 1 = 0. Thus the proof uses exact integer arithmetic. -/

namespace LogRank.TernaryProfiles

abbrev P := ℤ × ℤ
abbrev T := ZMod 3

def Vec : ℕ → Type
  | 0 => Unit
  | n+1 => T × Vec n

instance vecFinite (n : ℕ) : Fintype (Vec n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (T × Vec n))

def dot : (n : ℕ) → Vec n → Vec n → T
  | 0, _, _ => 0
  | n+1, (a,x), (b,y) => a*b + dot n x y

def rotOne : P →+ P :=
  { toFun := fun x ↦ (-x.2, x.1-x.2)
    map_zero' := by decide
    map_add' := fun x y ↦ by ext <;> simp <;> ring }

def rot (i : T) : P →+ P :=
  if i=0 then AddMonoidHom.id P else if i=1 then rotOne else rotOne.comp rotOne

def phase (i : T) := rot i ((1,0) : P)

theorem phase_add (i j : T) : phase (i+j) = rot i (phase j) := by
  fin_cases i <;> fin_cases j <;> decide

def power (v : P) : ℤ := v.1^2-v.1*v.2+v.2^2

theorem power_nonneg (v : P) : 0 ≤ power v := by
  unfold power
  nlinarith [sq_nonneg (v.1-v.2), sq_nonneg v.1, sq_nonneg v.2]

private theorem energy_three (v : T → P) :
    (∑ k : T, power (∑ j : T, rot (k*j) (v j))) = 3*∑ j : T, power (v j) := by
  change (∑ k : Fin 3, power (∑ j : Fin 3, rot (k*j) (v j))) = 3*∑ j : Fin 3, power (v j)
  simp only [Fin.sum_univ_three]
  change power (v 0+v 1+v 2) + power (v 0+rotOne (v 1)+rotOne (rotOne (v 2))) +
    power (v 0+rotOne (rotOne (v 1))+rotOne (v 2)) = _
  simp [power, rotOne]
  ring

def fourier (n : ℕ) (f : Vec n → ℤ) (x : Vec n) : P := ∑ y, f y • phase (dot n x y)

private theorem fourier_step (n : ℕ) (f : Vec (n+1) → ℤ) (k : T) (x : Vec n) :
    fourier (n+1) f (k,x) = ∑ j : T, rot (k*j) (fourier n (fun y ↦ f (j,y)) x) := by
  change (∑ y : T × Vec n, f y • phase (dot (n+1) (k,x) y)) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [fourier, dot, phase_add, map_sum, map_zsmul]

/-- Unnormalized Parseval identity. -/
theorem parseval (n : ℕ) (f : Vec n → ℤ) :
    ∑ x, power (fourier n f x) = 3^n * ∑ y, (f y)^2 := by
  induction n with
  | zero =>
    simp [Vec, fourier, dot, phase, rot, power]
  | succ n ih =>
    change (∑ u : T × Vec n, power (fourier (n+1) f u)) =
      3^(n+1) * ∑ v : T × Vec n, (f v)^2
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [fourier_step, energy_three]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [ih]
    rw [← Finset.mul_sum, pow_succ]
    ring


def coordSum : P →+ ℤ :=
  { toFun := fun v ↦ v.1 + v.2
    map_zero' := by decide
    map_add' := fun x y ↦ by simp; ring }

theorem binary_dot_product_bound (n : ℕ) (A B : Finset (Vec n))
    (h : ∀ x ∈ A, ∀ y ∈ B, dot n x y = 0 ∨ dot n x y = 1) :
    A.card * B.card ≤ 4 * 3^n := by
  classical
  let f (y : Vec n) : ℤ := if y ∈ B then 1 else 0
  have hsum (x : Vec n) (hx : x ∈ A) : coordSum (fourier n f x) = (B.card : ℤ) := by
    calc coordSum (fourier n f x) = ∑ y, if y ∈ B then (1:ℤ) else 0 := by
           rw [fourier, map_sum]
           apply Finset.sum_congr rfl
           intro y _
           by_cases hy : y ∈ B
           · rcases h x hx y hy with hz|hz <;> simp [f, hy, hz] <;> decide
           · simp [f, hy]
         _ = _ := by simp
  have hb (x : Vec n) (hx : x ∈ A) : (B.card : ℤ)^2 ≤ 4*power (fourier n f x) := by
    rw [← hsum x hx]
    change ((fourier n f x).1 + (fourier n f x).2)^2 ≤ _
    unfold power
    nlinarith [sq_nonneg ((fourier n f x).1 - (fourier n f x).2)]
  have ha := Finset.sum_le_sum hb
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at ha
  have hall := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun x _ _ ↦ power_nonneg (fourier n f x))
  have e := ha.trans (mul_le_mul_of_nonneg_left hall (by decide : (0:ℤ)≤4))
  have f2 : (∑ y, (f y)^2) = (B.card : ℤ) := by
    calc (∑ y, (f y)^2) = ∑ y, if y ∈ B then (1:ℤ) else 0 := by
           apply Finset.sum_congr rfl
           intro y _
           by_cases hy : y ∈ B <;> simp [f, hy]
         _ = _ := by simp
  rw [parseval, f2] at e
  by_cases he : B.card = 0
  · simp [he]
  have hp : (0:ℤ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero he
  have hprod : (A.card : ℤ) * B.card ≤ 4 * 3^n := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith
  exact_mod_cast hprod


def encode : (n : ℕ) → (Fin n → T) → Vec n
  | 0, _ => ()
  | n+1, v => (v 0, encode n (fun i ↦ v i.succ))

theorem dot_encode (n : ℕ) (a b : Fin n → T) :
    dot n (encode n a) (encode n b) = ∑ i, a i * b i := by
  induction n with
  | zero => simp [encode, dot]
  | succ n ih => simp [encode, dot, Fin.sum_univ_succ, ih]

/-- Both sides of an arbitrary matrix factor through two spectra whose
cardinalities satisfy the Fourier bound, including when the original inputs repeat. -/
theorem rank_profiles {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y T)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) :
    ∃ (A B : Finset (Vec M.rank)) (a : X → A) (b : Y → B),
      A.card * B.card ≤ 4 * 3^M.rank ∧ ∀ i j, dot M.rank (a i).val (b j).val = M i j := by
  classical
  let W := Submodule.span T (Set.range M.col)
  let basis := Module.finBasisOfFinrankEq T W M.rank_eq_finrank_span_cols.symm
  let col (j : Y) : W := ⟨M.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let a (i : X) := encode M.rank (fun t ↦ (basis t).val i)
  let b (j : Y) := encode M.rank (fun t ↦ (basis.repr (col j)) t)
  have e (i : X) (j : Y) : dot M.rank (a i) (b j) = M i j := by
    rw [show dot M.rank (a i) (b j) = ∑ t, (basis t).val i * (basis.repr (col j)) t from
      dot_encode M.rank _ _]
    have h := congrArg (fun v : W ↦ v.val i) (basis.sum_repr (col j))
    simpa [Finset.sum_apply, col, mul_comm] using h
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  have bound := binary_dot_product_bound M.rank A B (by
    rintro _ hu _ hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    rw [e]
    exact hM i j)
  exact ⟨A, B, (fun i ↦ ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩),
    (fun j ↦ ⟨b j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩), bound, e⟩

/-- A reduced Boolean matrix has at most 4·3^t entries, where t is its
ternary rank. Repeated rows and columns may be removed before applying the bound. -/
theorem reduced_matrix_size {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y T)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1)
    (hX : Function.Injective M.row) (hY : Function.Injective M.col) :
    Fintype.card X * Fintype.card Y ≤ 4 * 3^M.rank := by
  obtain ⟨A,B,a,b,bound,e⟩ := rank_profiles M hM
  have ia : Function.Injective a := by
    intro i i' he
    apply hX
    funext j
    change M i j = M i' j
    rw [← e, he, e]
  have ib : Function.Injective b := by
    intro j j' he
    apply hY
    funext i
    change M i j = M i j'
    rw [← e, he, e]
  have h := Nat.mul_le_mul (Fintype.card_le_of_injective a ia) (Fintype.card_le_of_injective b ib)
  exact h.trans (by simpa using bound)

end LogRank.TernaryProfiles
