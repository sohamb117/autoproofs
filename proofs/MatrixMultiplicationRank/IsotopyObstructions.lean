import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MatrixProductIsotopy

open Matrix Polynomial

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
abbrev Square (n R : Type*) := Matrix n n R

def change (P Q : (Square n R)ˣ) (A : Square n R) : Square n R :=
  (P : Square n R) * A * ((Q⁻¹ : (Square n R)ˣ) : Square n R)

/-- Basis changes in the three factors cancel cyclically, leaving conjugation at the first space. -/
theorem cycle_change (P Q U : (Square n R)ˣ) (A B C : Square n R) :
    change P Q A * change Q U B * change U P C = change P P (A * B * C) := by
  simp only [change, mul_assoc, Units.inv_mul_cancel_left]

theorem weighted_cycle_change (P Q U : (Square n R)ˣ) (A B C : Square n R) (w : R) :
    w • (change P Q A * change Q U B * change U P C) = change P P (w • (A * B * C)) := by
  rw [cycle_change]
  simp only [change, Matrix.mul_smul, Matrix.smul_mul]

theorem weighted_trace_change (P Q U : (Square n R)ˣ) (A B C : Square n R) (w : R) :
    (w • (change P Q A * change Q U B * change U P C)).trace = (w • (A * B * C)).trace := by
  rw [weighted_cycle_change]
  exact Matrix.trace_units_conj P _

omit [DecidableEq n] in
/-- Integral coordinates of the weighted marked simple tensor imply integral entries
of its complete cycle matrix, even when no chosen individual factors are integral. -/
theorem cycle_entry_mem (S : Subring R) (w : R) (A B C : Square n R)
    (h : ∀ i j k l : n, w * A i j * B j k * C k l ∈ S) (i l : n) :
    (w • (A * B * C)) i l ∈ S := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply S.sum_mem
  intro k _
  apply S.sum_mem
  intro j _
  simpa only [mul_assoc] using h i j k l

omit [DecidableEq n] in
theorem trace_mem (S : Subring R) (w : R) (A B C : Square n R)
    (h : ∀ i j k : n, w * A i j * B j k * C k i ∈ S) :
    (w • (A * B * C)).trace ∈ S := by
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  apply S.sum_mem; intro i _
  apply S.sum_mem; intro k _
  apply S.sum_mem; intro j _
  simpa only [mul_assoc] using h i j k

/-- The rational numbers integral at two, recognized on their reduced denominators. -/
def integralAtTwo : Subring ℚ where
  carrier := {q | ¬2 ∣ q.den}
  one_mem' := by decide
  zero_mem' := by decide
  add_mem' := by
    intro a b ha hb hd
    exact ((Nat.Prime.dvd_mul Nat.prime_two).mp (hd.trans (Rat.add_den_dvd a b))).elim ha hb
  mul_mem' := by
    intro a b ha hb hd
    exact ((Nat.Prime.dvd_mul Nat.prime_two).mp (hd.trans (Rat.mul_den_dvd a b))).elim ha hb
  neg_mem' := by
    intro a ha
    change ¬2 ∣ (-a).den
    simpa only [Rat.den_neg_eq_den] using ha

theorem three_halves_persists (A B C : Square n ℚ) (w : ℚ)
    (h : (w • (A * B * C)).trace = 3/2) (P Q U : (Square n ℚ)ˣ) :
    ∃ i j k : n, 2 ∣ (w * change P Q A i j * change Q U B j k * change U P C k i).den := by
  by_contra! hgood
  have hm := trace_mem integralAtTwo w (change P Q A) (change Q U B) (change U P C) hgood
  rw [weighted_trace_change, h] at hm
  change ¬2 ∣ (3/2 : ℚ).den at hm
  have he : (3/2 : ℚ) = ⟨3, 2, by decide, by decide⟩ := by
    rw [Rat.mk'_eq_divInt, Rat.divInt_eq_div]
    norm_num
  rw [he] at hm
  exact hm (by decide)

theorem conjugate_charpoly (P : (Matrix n n R)ˣ) (M : Matrix n n R) :
    ((P : Matrix n n R) * M * (↑P⁻¹ : Matrix n n R)).charpoly = M.charpoly := by
  let cp : Matrix n n R →+* Matrix n n (Polynomial R) := Polynomial.C.mapMatrix
  let p := Units.map cp.toMonoidHom P
  have comm := Matrix.scalar_commute (n := n) (X : Polynomial R)
    (fun a => Commute.all _ a) (p : Matrix n n (Polynomial R))
  have scalarConj : (p : Matrix n n (Polynomial R)) * Matrix.scalar n X *
      (↑p⁻¹ : Matrix n n (Polynomial R)) = Matrix.scalar n X := by
    rw [← comm.eq, mul_assoc, Units.mul_inv, mul_one]
  have eq : (((P : Matrix n n R) * M * (↑P⁻¹ : Matrix n n R))).charmatrix =
      (p : Matrix n n (Polynomial R)) * M.charmatrix * (↑p⁻¹ : Matrix n n (Polynomial R)) := by
    change Matrix.scalar n X - cp ((P : Matrix n n R)*M*(↑P⁻¹ : Matrix n n R)) =
      (p : Matrix n n (Polynomial R)) * (Matrix.scalar n X - cp M) * (↑p⁻¹ : Matrix n n (Polynomial R))
    rw [mul_sub, sub_mul, scalarConj, map_mul, map_mul]
    rfl
  exact (congrArg Matrix.det eq).trans (Matrix.det_units_conj p _)

theorem charpoly_coeff_mem (S : Subring R) (M : Matrix n n R)
    (h : ∀ i j, M i j ∈ S) (k : ℕ) : M.charpoly.coeff k ∈ S := by
  let A : Matrix n n S := fun i j => ⟨M i j, h i j⟩
  have hm : A.map S.subtype = M := rfl
  rw [← hm, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (A.charpoly.coeff k).property

/-- A pole in any coefficient of the cycle characteristic polynomial survives every
rational basis change as a pole in a tensor coordinate of the marked term. -/
theorem charpoly_pole_persists (A B C : Square n ℚ) (w : ℚ) (t : ℕ)
    (h : 2 ∣ ((w • (A * B * C)).charpoly.coeff t).den) (P Q U : (Square n ℚ)ˣ) :
    ∃ i j k l : n, 2 ∣ (w * change P Q A i j * change Q U B j k * change U P C k l).den := by
  by_contra! hgood
  have hm := charpoly_coeff_mem integralAtTwo _ (cycle_entry_mem integralAtTwo w
    (change P Q A) (change Q U B) (change U P C) hgood) t
  rw [weighted_cycle_change] at hm
  simp only [change, conjugate_charpoly] at hm
  exact hm h

#print axioms conjugate_charpoly
#print axioms charpoly_coeff_mem
#print axioms charpoly_pole_persists
#print axioms cycle_change
#print axioms weighted_cycle_change
#print axioms weighted_trace_change
#print axioms cycle_entry_mem
#print axioms three_halves_persists

end MatrixProductIsotopy

namespace MatrixProductIsotopy.Corpus

structure Term where
  twiceWeight : ℤ
  a : Array ℤ
  b : Array ℤ
  c : Array ℤ
  deriving Inhabited

def component (x : Term) (i j k : Fin 9) : ℤ :=
  x.twiceWeight * x.a[i.val]! * x.b[j.val]! * x.c[k.val]!

def target (i j k : Fin 9) : ℤ :=
  if i.val % 3 = j.val / 3 ∧ j.val % 3 = k.val / 3 ∧ k.val % 3 = i.val / 3 then 1 else 0

theorem half_sum (s : List ℤ) :
    (s.map (fun (a : ℤ) => (a : ℚ)/2)).sum = (s.sum : ℚ)/2 := by
  induction s with
  | nil => simp
  | cons a s h =>
    simp only [List.map_cons, List.sum_cons, h, Int.cast_add, add_div]

/-- The table weights are all doubled. Clearing this common denominator is exact. -/
theorem rational_formula (terms : List Term) (i j k : Fin 9)
    (check : (terms.map (fun t => component t i j k)).sum = 2 * target i j k) :
    (terms.map (fun t => (component t i j k : ℚ)/2)).sum = (target i j k : ℚ) := by
  have h := half_sum (terms.map (fun t => component t i j k))
  simp only [List.map_map, Function.comp_def, check, Int.cast_mul, Int.cast_ofNat] at h
  rw [h]
  ring

def matrix (v : Array ℤ) : Matrix (Fin 3) (Fin 3) ℚ := fun i j => v[3*i.val+j.val]!

end MatrixProductIsotopy.Corpus

namespace MarkedScheme218
open Matrix MatrixProductIsotopy.Corpus

def terms : List Term := [
  ⟨2, #[0, 0, 1, 0, 0, 0, 0, 0, -1], #[0, 0, 0, 0, 0, 0, 0, 1, 1], #[0, 0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨2, #[1, -1, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 1, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, #[0, 0, 0, 0, 1, -1, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 1], #[0, 0, 0, 0, 0, 0, 0, 1, 0]⟩,
  ⟨-2, #[0, 1, 0, 0, 0, 0, 0, -1, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 1]⟩,
  ⟨-2, #[0, 1, 1, 0, 0, 0, 0, 0, 0], #[1, -1, 0, 0, 0, 0, -1, 1, 0], #[1, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 1, 0, 0, 1, 0], #[0, 0, 0, 1, -1, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 0, 1, 0, 0, 1], #[0, 0, 0, 0, 0, 0, 1, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-2, #[0, 0, 0, 0, 0, 0, 1, -1, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 1, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 1, -1, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, #[0, 0, 0, 1, 0, -1, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 1, 0, 0, -1, -1, 0]⟩,
  ⟨2, #[1, 0, 1, 0, 0, 0, 0, 0, 0], #[1, -1, 0, 0, 0, 0, 0, 0, 0], #[1, 0, 0, 0, -1, 0, 0, 0, 0]⟩,
  ⟨-2, #[0, 0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 1, 0, 0, 1], #[0, 1, -1, 0, 0, 0, 0, -1, 0]⟩,
  ⟨2, #[0, 1, 0, 0, 0, 0, 0, 0, 0], #[1, -1, 0, 1, -1, 0, -1, 1, 0], #[1, 0, 0, 0, 0, 0, -1, 0, -1]⟩,
  ⟨2, #[0, 0, 0, 0, 0, 0, 1, 0, 0], #[0, 1, 0, 0, 1, 0, 0, 0, 0], #[1, 0, 0, 1, -1, 1, -1, 0, -1]⟩,
  ⟨1, #[0, 0, 0, 0, 0, 0, 0, 0, 1], #[1, 0, 1, 1, 0, 1, -1, 2, 1], #[0, 0, 0, 0, 0, 1, 2, 0, 1]⟩,
  ⟨1, #[0, 0, 0, 0, 0, 0, 0, 0, 1], #[1, 0, 1, 1, 0, 1, -1, 0, 1], #[0, 2, -2, 0, 0, -1, 0, 0, 1]⟩,
  ⟨2, #[1, 0, 1, -1, 0, 1, -1, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0], #[1, 0, 0, 1, 1, 0, -1, 0, 0]⟩,
  ⟨2, #[1, 0, 1, -1, 0, 0, -1, 0, 0], #[1, -1, 0, 0, 0, 0, 0, -1, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 1, 0, 0, 0, 0, 0, 0, -1], #[1, 0, 1, 1, 0, 1, -1, 1, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 1]⟩,
  ⟨-2, #[1, 0, 0, -1, 0, 1, -1, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 1, 0], #[1, 0, 0, 1, 0, 0, -1, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 1, 0, 0, 0, -1], #[1, 0, 1, 1, 0, 1, 0, 0, 1], #[0, 1, -1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 1, 0, 1, 0, 0], #[1, 0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 1, 0, 0, 0, 0, -1, 0, 0], #[0, 1, 1, 0, 1, 0, 0, 0, 0], #[1, 0, 0, 1, 0, 0, -1, 0, -1]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem all_729_integer : ∀ i j k : Fin 9,
    (terms.map (fun t => component t i j k)).sum = 2 * target i j k := by decide

theorem scheme_identity (i j k : Fin 9) :
    (terms.map (fun t => (component t i j k : ℚ)/2)).sum = (target i j k : ℚ) :=
  rational_formula terms i j k (all_729_integer i j k)

def marked : Term := terms[14]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem marked_trace :
    (((marked.twiceWeight : ℚ)/2) • ((matrix marked.a) * (matrix marked.b) * (matrix marked.c))).trace
      = 3/2 := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply,
    smul_eq_mul, marked, terms, matrix]

#print axioms all_729_integer
#print axioms scheme_identity
#print axioms marked_trace
end MarkedScheme218

namespace MarkedScheme701
open Matrix MatrixProductIsotopy.Corpus

def terms : List Term := [
  ⟨-2, #[0, 0, 0, 1, 0, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 1], #[0, 0, 0, 0, 0, 0, 1, -1, 1]⟩,
  ⟨-2, #[0, 0, 0, 0, 0, 0, 0, 1, 0], #[0, 1, 0, 0, -1, 0, 0, 1, 0], #[0, 0, 0, 1, 0, 1, 0, 0, 0]⟩,
  ⟨-2, #[0, 0, 0, 0, 0, 0, 1, 1, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, -1, 0, 0, 0]⟩,
  ⟨2, #[1, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 1, 0, 0, 0], #[1, 0, 0, -1, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[1, 0, 1, 0, 0, 0, -1, 0, -1], #[0, 0, 0, 0, 0, 0, 1, 0, 1], #[0, 0, 0, 0, 0, 0, 1, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 1, 0, 1, 1, 0, 1], #[0, 0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 1]⟩,
  ⟨2, #[0, 0, 0, 1, 1, 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 1, 0, 0, 0, 1, -1, 0]⟩,
  ⟨2, #[0, 1, 1, 0, 1, 1, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0], #[0, 1, -1, 0, 0, 0, -1, 0, 0]⟩,
  ⟨2, #[0, 1, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 1, 1, 0, 0, 0], #[1, -1, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, #[0, 0, 0, 0, 0, 0, 0, 1, 1], #[0, 0, 0, 0, 0, 0, 0, 1, 0], #[0, 0, 0, 0, 1, -1, 1, -1, 1]⟩,
  ⟨-2, #[0, 1, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 1, 1, 0, 0], #[1, 0, 0, 0, 0, 0, -1, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 1, 0, 0, 0, 0, 0], #[1, 1, 1, 0, 0, 0, 0, -1, -1], #[0, 0, 0, 0, 1, 0, 0, 0, 0]⟩,
  ⟨-2, #[1, 0, 0, 0, 0, 0, -1, 0, 0], #[1, 1, 1, 0, 0, 0, -1, 0, -1], #[0, 0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[0, 0, 0, 0, 1, 0, 0, 0, 0], #[1, 0, 0, 0, 1, 1, 0, 0, 0], #[1, -1, 1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨1, #[0, 0, 0, 1, 0, 1, 0, -1, 1], #[0, 0, 1, 0, 0, 1, 0, 0, -1], #[0, 0, 1, 0, 0, 0, 0, 0, -1]⟩,
  ⟨-2, #[0, 0, 1, 0, 0, 0, 0, 1, 0], #[0, 0, 0, 1, 1, 1, 0, -1, 0], #[0, 0, 0, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-2, #[0, 1, 1, 0, 1, 0, 0, 0, 0], #[0, 0, 0, 1, 1, 1, -1, 0, 0], #[1, -1, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨2, #[1, 0, 0, 0, -1, 0, 0, 0, 0], #[1, 0, 0, -1, 0, -1, 0, 0, 0], #[1, 0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨-1, #[0, 0, 0, 1, 0, 1, 0, 1, 1], #[0, 0, 1, 0, 0, -1, 0, -2, -1], #[0, 0, 0, 0, 1, 0, 1, -1, 1]⟩,
  ⟨2, #[1, 0, 0, 0, 0, -1, -1, 0, -1], #[0, 0, 1, 0, 0, 0, -1, 0, -1], #[0, 0, 1, 0, 0, 0, 1, 0, 0]⟩,
  ⟨2, #[1, 0, 0, 0, 0, 0, 0, 1, 0], #[0, 1, 0, 1, 0, 1, 0, 0, 0], #[0, 0, 1, 1, 0, 0, 0, 0, 0]⟩,
  ⟨-1, #[0, 0, 0, 1, 0, -1, 0, -1, -1], #[1, 0, 1, 0, 0, 0, 0, 0, -1], #[0, 0, 1, 0, 1, 0, 1, -1, 0]⟩,
  ⟨-1, #[0, 0, 0, 1, 2, 1, 0, 1, 1], #[1, 0, 0, 0, 0, 1, 0, 0, 0], #[0, 0, 1, 0, 1, 0, 1, -1, 0]⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem all_729_integer : ∀ i j k : Fin 9,
    (terms.map (fun t => component t i j k)).sum = 2 * target i j k := by decide

theorem scheme_identity (i j k : Fin 9) :
    (terms.map (fun t => (component t i j k : ℚ)/2)).sum = (target i j k : ℚ) :=
  rational_formula terms i j k (all_729_integer i j k)

def marked : Term := terms[21]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem marked_trace :
    (((marked.twiceWeight : ℚ)/2) • ((matrix marked.a) * (matrix marked.b) * (matrix marked.c))).trace
      = 1 := by
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply,
    smul_eq_mul, marked, terms, matrix]

def cycle : Matrix (Fin 3) (Fin 3) ℚ :=
  ((marked.twiceWeight : ℚ)/2) • ((matrix marked.a) * (matrix marked.b) * (matrix marked.c))

theorem marked_cycle_matrix : cycle = !![0,0,0; -1,1,-1/2; -1/2,1/2,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cycle, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_succ, marked, terms, matrix]

open Polynomial

theorem marked_charpoly : cycle.charpoly = X^3-X^2+C (1/4)*X := by
  rw [marked_cycle_matrix, Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  have hc : (C (1/4) : Polynomial ℚ) = -(C (-1/2) * C (1/2)) := by
    rw [← map_mul, ← map_neg]
    norm_num
  simp only [one_div] at hc
  rw [hc]
  ring

theorem marked_second : cycle.charpoly.coeff 1 = 1/4 := by
  rw [marked_charpoly]
  simp [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow]

#print axioms marked_second
#print axioms all_729_integer
#print axioms scheme_identity
#print axioms marked_trace
end MarkedScheme701

namespace VerifiedIsotopyObstructions
open MatrixProductIsotopy MatrixProductIsotopy.Corpus

abbrev M₃ := Matrix (Fin 3) (Fin 3) ℚ

theorem scheme218_not_integralizable (P Q U : M₃ˣ) :
    let t := MarkedScheme218.marked
    ∃ i j k : Fin 3, 2 ∣ (((t.twiceWeight : ℚ)/2) * change P Q (matrix t.a) i j *
      change Q U (matrix t.b) j k * change U P (matrix t.c) k i).den := by
  exact three_halves_persists _ _ _ _ MarkedScheme218.marked_trace P Q U

theorem scheme701_not_integralizable (P Q U : M₃ˣ) :
    let t := MarkedScheme701.marked
    ∃ i j k l : Fin 3, 2 ∣ (((t.twiceWeight : ℚ)/2) * change P Q (matrix t.a) i j *
      change Q U (matrix t.b) j k * change U P (matrix t.c) k l).den := by
  apply charpoly_pole_persists _ _ _ _ 1 _ P Q U
  change 2 ∣ (MarkedScheme701.cycle.charpoly.coeff 1).den
  rw [MarkedScheme701.marked_second]
  have he : (1/4 : ℚ) = ⟨1, 4, by decide, by decide⟩ := by
    rw [Rat.mk'_eq_divInt, Rat.divInt_eq_div]
    norm_num
  rw [he]
  decide

#print axioms scheme218_not_integralizable
#print axioms scheme701_not_integralizable
end VerifiedIsotopyObstructions
