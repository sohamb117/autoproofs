import proofs.MatrixMultiplicationRank.StrassenObstruction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace ThreeCoreFibre
open Matrix
abbrev M3 (F : Type*) := Matrix (Fin 3) (Fin 3) F

def admits {F : Type*} [CommRing F] (s : Fin 3 → M3 F) : Prop :=
  ∃ (B C : M3 F) (d : Fin 3 → Fin 3 → F), ∀ i, s i = B * diagonal (d i) * C

def entry {F : Type*} [CommRing F] (s : Fin 3 → M3 F) (a b c i j : Fin 3) : F :=
  ((s a) * (s b).adjugate * (s c) - (s c) * (s b).adjugate * (s a)) i j

theorem entry_zero {F : Type*} [CommRing F] {s : Fin 3 → M3 F}
    (h : admits s) (a b c i j : Fin 3) : entry s a b c i j = 0 := by
  obtain ⟨B,C,d,hh⟩ := h
  simp only [entry, hh, ThreeProductCore.strassen_slice B C (d a) (d b) (d c), sub_self, Matrix.zero_apply]

variable {F : Type*} [Field F] [CharZero F]



/-- Corpus scheme 17834, deletion 16, marked products [6, 7, 11]. -/
def fibre1 (t0 : F) : Fin 3 → M3 F :=
  ![!![1, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, -1, 0; t0, t0, -t0],
    !![0, 0, 0; 1, 1, 0; -t0 - 1, -t0 - 1, t0 + 1]]

theorem exclude1 (t0 : F) : ¬ admits (fibre1 t0) := by
  intro h
  have h0 : (-t0 : F) = 0 := by
    calc
      _ = entry (fibre1 t0) 0 1 2 1 0 := by
        simp [fibre1, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 1 2 1 0
  have h1 : (-t0 - 1 : F) = 0 := by
    calc
      _ = entry (fibre1 t0) 0 2 1 1 0 := by
        simp [fibre1, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 2 1 1 0
  have impossible : (1 : F) = 0 := by
    linear_combination (1) * h0 + (-1) * h1
  exact (by norm_num : (1 : F) ≠ 0) impossible


/-- Corpus scheme 26992, deletion 16, marked products [10, 15, 17]. -/
def fibre2 (t0 t1 t2 : F) : Fin 3 → M3 F :=
  ![!![t0 + 1, t1, t2; -t0, -t1, -t2; -t0, -t1, -t2],
    !![t0, t1 + 1, t2 + 1; -t0, -t1, -t2 - 1; -t0, -t1, -t2],
    !![0, 0, 0; 0, 0, 0; 0, 0, -1]]

theorem exclude2 (t0 t1 t2 : F) : ¬ admits (fibre2 t0 t1 t2) := by
  intro h
  have h0 : (t1 - t2 : F) = 0 := by
    calc
      _ = entry (fibre2 t0 t1 t2) 1 0 2 0 2 := by
        simp [fibre2, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 1 0 2 0 2
  have h1 : (-t1 : F) = 0 := by
    calc
      _ = entry (fibre2 t0 t1 t2) 1 0 2 1 2 := by
        simp [fibre2, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 1 0 2 1 2
  have h2 : (t0 + t2 + 1 : F) = 0 := by
    calc
      _ = entry (fibre2 t0 t1 t2) 0 1 2 0 2 := by
        simp [fibre2, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 1 2 0 2
  have h3 : (-t0 : F) = 0 := by
    calc
      _ = entry (fibre2 t0 t1 t2) 0 1 2 1 2 := by
        simp [fibre2, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 1 2 1 2
  have impossible : (1 : F) = 0 := by
    linear_combination (1) * h0 + (1) * h1 + (1) * h2 + (1) * h3
  exact (by norm_num : (1 : F) ≠ 0) impossible


/-- Corpus scheme 26992, deletion 15, marked products [10, 16, 17]. -/
def fibre3 (t0 t1 t2 : F) : Fin 3 → M3 F :=
  ![!![1, 0, 0; -t0, -t1, -t2; -t0, -t1, -t2],
    !![0, 1, -1; -t0, -t1, -t2 - 1; -t0, -t1, -t2],
    !![0, 0, 0; 0, 0, 0; 0, 0, -1]]

theorem exclude3 (t0 t1 t2 : F) : ¬ admits (fibre3 t0 t1 t2) := by
  intro h
  have h0 : (-t1 - t2 : F) = 0 := by
    calc
      _ = entry (fibre3 t0 t1 t2) 1 0 2 0 2 := by
        simp [fibre3, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 1 0 2 0 2
  have h1 : (t1 + t2 + 1 : F) = 0 := by
    calc
      _ = entry (fibre3 t0 t1 t2) 0 1 2 0 2 := by
        simp [fibre3, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 1 2 0 2
  have impossible : (1 : F) = 0 := by
    linear_combination (1) * h0 + (1) * h1
  exact (by norm_num : (1 : F) ≠ 0) impossible


/-- Corpus scheme 11086, deletion 21, marked products [10, 12, 15]. -/
def fibre4 (t0 : F) : Fin 3 → M3 F :=
  ![!![1, -1, -2; 0, 0, 0; 0, -2, -4],
    !![0, 1, 2; 0, -1, 0; 0, 2, 4],
    !![0, -t0, 0; 0, -t0, 0; 0, -2*t0, 2]]

theorem exclude4 (t0 : F) : ¬ admits (fibre4 t0) := by
  intro h
  have h0 : (4 : F) = 0 := by
    calc
      _ = entry (fibre4 t0) 0 1 2 0 2 := by
        simp [fibre4, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 1 2 0 2
  have impossible : (4 : F) = 0 := by
    linear_combination (1) * h0
  exact (by norm_num : (4 : F) ≠ 0) impossible


/-- Corpus scheme 11086, deletion 21, marked products [10, 12, 15]. -/
def fibre5 (t0 : F) : Fin 3 → M3 F :=
  ![!![1 - t0, t0 - 1, 2*t0 - 2; -t0, t0, 2*t0; -2*t0, 2*t0 - 2, 4*t0 - 4],
    !![t0, 1 - t0, 2 - 2*t0; t0, -t0 - 1, -2*t0; 2*t0, 2 - 2*t0, 4 - 4*t0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 2]]

theorem exclude5 (t0 : F) : ¬ admits (fibre5 t0) := by
  intro h
  have h0 : (-4*t0 : F) = 0 := by
    calc
      _ = entry (fibre5 t0) 1 0 2 2 0 := by
        simp [fibre5, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 1 0 2 2 0
  have h1 : (4 - 4*t0 : F) = 0 := by
    calc
      _ = entry (fibre5 t0) 1 0 2 2 1 := by
        simp [fibre5, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 1 0 2 2 1
  have impossible : (4 : F) = 0 := by
    linear_combination (-1) * h0 + (1) * h1
  exact (by norm_num : (4 : F) ≠ 0) impossible


/-- Corpus scheme 26992, deletion 16, marked products [7, 15, 17]. -/
def fibre6 (t0 t1 t2 : F) : Fin 3 → M3 F :=
  ![!![t0 + 1, t1, t2; -t0, -t1, -t2; -t0, -t1, -t2],
    !![-t0, -t1 - 1, -t2 - 1; t0, t1 + 1, t2; t0, t1 + 1, t2 + 1],
    !![0, 0, 0; 0, 0, 0; 0, 0, -1]]

theorem exclude6 (t0 t1 t2 : F) : ¬ admits (fibre6 t0 t1 t2) := by
  intro h
  have h0 : (-t1 + t2 : F) = 0 := by
    calc
      _ = entry (fibre6 t0 t1 t2) 1 0 2 0 2 := by
        simp [fibre6, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 1 0 2 0 2
  have h1 : (-t2 : F) = 0 := by
    calc
      _ = entry (fibre6 t0 t1 t2) 1 0 2 1 2 := by
        simp [fibre6, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 1 0 2 1 2
  have h2 : (-t0 - t1 - 1 : F) = 0 := by
    calc
      _ = entry (fibre6 t0 t1 t2) 0 1 2 0 2 := by
        simp [fibre6, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 1 2 0 2
  have h3 : (t0 : F) = 0 := by
    calc
      _ = entry (fibre6 t0 t1 t2) 0 1 2 1 2 := by
        simp [fibre6, entry, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      _ = 0 := entry_zero h 0 1 2 1 2
  have impossible : (1 : F) = 0 := by
    linear_combination (1) * h0 + (1) * h1 + (-1) * h2 + (-1) * h3
  exact (by norm_num : (1 : F) ≠ 0) impossible

#print axioms exclude1
#print axioms exclude2
#print axioms exclude3
#print axioms exclude4
#print axioms exclude5
#print axioms exclude6
end ThreeCoreFibre
