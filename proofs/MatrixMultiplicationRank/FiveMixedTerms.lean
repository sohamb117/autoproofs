import proofs.MatrixMultiplicationRank.StructuralDefect
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FiveMixedTerms
open TensorDefect Matrix
abbrev Mat := M (Fin 3) ℚ

def A : Fin 5 → M (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; -1, 0, -1],
    !![1, 0, 0; -1, 0, -1; 1, 0, 1],
    !![0, 1, -1; 0, 0, 0; 1, 0, 1],
    !![1, 1, -1; -1, -1, 0; -1, -1, 1]]

def B : Fin 5 → M (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, -1; -1, -1, 0],
    !![0, 0, 1; 0, 0, -1; 0, -1, -1],
    !![0, 0, 0; 0, 0, 1; 1, 1, 0],
    !![0, 0, 0; 0, 0, 1; 0, -1, 1]]

def C : Fin 5 → M (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0; 0, 0, 0],
    !![0, 0, 1; 0, -1, -1; 0, -1, -1],
    !![0, 0, 1; 0, 0, -1; 1, 0, 0],
    !![0, 0, 1; 0, 0, 0; 1, 0, 1],
    !![0, 0, 1; 0, 0, -1; 0, -1, 0]]

theorem mixed (i j : Fin 5) : A i * (B j * C i) * A j = if i=j then A i else 0 := by
  revert i j
  decide +kernel

theorem rank_two_of_split {M : Mat} (P : Matrix (Fin 3) (Fin 2) ℚ)
    (Q : Matrix (Fin 2) (Fin 3) ℚ) (L : Matrix (Fin 2) (Fin 3) ℚ)
    (R : Matrix (Fin 3) (Fin 2) ℚ) (fact : P*Q=M) (minor : L*M*R=1) : M.rank=2 := by
  have hi := (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
  rw [fact] at hi
  have lo := (Matrix.rank_mul_le_left (L*M) R).trans (Matrix.rank_mul_le_right L M)
  rw [minor, Matrix.rank_one] at lo
  simp only [Fintype.card_fin] at hi lo
  omega

def pA : Fin 5 → Matrix (Fin 3) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1; 0, 0],
    !![0, 0; 0, 1; -1, -1],
    !![1, 0; -1, -1; 1, 1],
    !![0, 1; 0, 0; 1, 0],
    !![1, -1; -1, 0; -1, 1]]

def qA : Fin 5 → Matrix (Fin 2) (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0],
    !![1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 0, 0, 1],
    !![1, 0, 1; 0, 1, -1],
    !![1, 1, 0; 0, 0, 1]]

def lA : Fin 5 → Matrix (Fin 2) (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0],
    !![0, -1, -1; 0, 1, 0],
    !![1, 0, 0; -1, -1, 0],
    !![0, 0, 1; 1, 0, 0],
    !![0, -1, 0; -1, -1, 0]]

def rA : Fin 5 → Matrix (Fin 3) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1; 0, 0],
    !![1, 0; 0, 0; 0, 1],
    !![1, 0; 0, 0; 0, 1],
    !![1, 0; 0, 1; 0, 0],
    !![1, 0; 0, 0; 0, 1]]

theorem rank_A (i : Fin 5) : (A i).rank=2 := by
  have ok : ∀ j, pA j*qA j=A j ∧ lA j*A j*rA j=1 := by decide +kernel
  exact rank_two_of_split _ _ _ _ (ok i).1 (ok i).2

def pB : Fin 5 → Matrix (Fin 3) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1; 0, 0],
    !![0, 1; 0, -1; -1, 0],
    !![0, 1; 0, -1; -1, -1],
    !![0, 0; 0, 1; 1, 0],
    !![0, 0; 0, 1; -1, 1]]

def qB : Fin 5 → Matrix (Fin 2) (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0],
    !![1, 1, 0; 0, 0, 1],
    !![0, 1, 0; 0, 0, 1],
    !![1, 1, 0; 0, 0, 1],
    !![0, 1, 0; 0, 0, 1]]

def lB : Fin 5 → Matrix (Fin 2) (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0],
    !![0, 0, -1; 1, 0, 0],
    !![-1, 0, -1; 1, 0, 0],
    !![0, 0, 1; 0, 1, 0],
    !![0, 1, -1; 0, 1, 0]]

def rB : Fin 5 → Matrix (Fin 3) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1; 0, 0],
    !![1, 0; 0, 0; 0, 1],
    !![0, 0; 1, 0; 0, 1],
    !![1, 0; 0, 0; 0, 1],
    !![0, 0; 1, 0; 0, 1]]

theorem rank_B (i : Fin 5) : (B i).rank=2 := by
  have ok : ∀ j, pB j*qB j=B j ∧ lB j*B j*rB j=1 := by decide +kernel
  exact rank_two_of_split _ _ _ _ (ok i).1 (ok i).2

def pC : Fin 5 → Matrix (Fin 3) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1; 0, 0],
    !![0, 1; -1, -1; -1, -1],
    !![0, 1; 0, -1; 1, 0],
    !![0, 1; 0, 0; 1, 1],
    !![0, 1; 0, -1; -1, 0]]

def qC : Fin 5 → Matrix (Fin 2) (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0],
    !![0, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 0, 1],
    !![1, 0, 0; 0, 0, 1],
    !![0, 1, 0; 0, 0, 1]]

def lC : Fin 5 → Matrix (Fin 2) (Fin 3) ℚ :=
  ![!![1, 0, 0; 0, 1, 0],
    !![-1, -1, 0; 1, 0, 0],
    !![0, 0, 1; 1, 0, 0],
    !![-1, 0, 1; 1, 0, 0],
    !![0, 0, -1; 1, 0, 0]]

def rC : Fin 5 → Matrix (Fin 3) (Fin 2) ℚ :=
  ![!![1, 0; 0, 1; 0, 0],
    !![0, 0; 1, 0; 0, 1],
    !![1, 0; 0, 0; 0, 1],
    !![1, 0; 0, 0; 0, 1],
    !![0, 0; 1, 0; 0, 1]]

theorem rank_C (i : Fin 5) : (C i).rank=2 := by
  have ok : ∀ j, pC j*qC j=C j ∧ lC j*C j*rC j=1 := by decide +kernel
  exact rank_two_of_split _ _ _ _ (ok i).1 (ok i).2

private theorem a000 : A 0 0 0 = (1 : ℚ) := by decide +kernel
private theorem a001 : A 0 0 1 = (0 : ℚ) := by decide +kernel
private theorem a002 : A 0 0 2 = (0 : ℚ) := by decide +kernel
private theorem a010 : A 0 1 0 = (0 : ℚ) := by decide +kernel
private theorem a011 : A 0 1 1 = (1 : ℚ) := by decide +kernel
private theorem a012 : A 0 1 2 = (0 : ℚ) := by decide +kernel
private theorem a020 : A 0 2 0 = (0 : ℚ) := by decide +kernel
private theorem a021 : A 0 2 1 = (0 : ℚ) := by decide +kernel
private theorem a022 : A 0 2 2 = (0 : ℚ) := by decide +kernel
private theorem c000 : C 0 0 0 = (1 : ℚ) := by decide +kernel
private theorem c001 : C 0 0 1 = (0 : ℚ) := by decide +kernel
private theorem c002 : C 0 0 2 = (0 : ℚ) := by decide +kernel
private theorem c010 : C 0 1 0 = (0 : ℚ) := by decide +kernel
private theorem c011 : C 0 1 1 = (1 : ℚ) := by decide +kernel
private theorem c012 : C 0 1 2 = (0 : ℚ) := by decide +kernel
private theorem c020 : C 0 2 0 = (0 : ℚ) := by decide +kernel
private theorem c021 : C 0 2 1 = (0 : ℚ) := by decide +kernel
private theorem c022 : C 0 2 2 = (0 : ℚ) := by decide +kernel
private theorem a100 : A 1 0 0 = (0 : ℚ) := by decide +kernel
private theorem a101 : A 1 0 1 = (0 : ℚ) := by decide +kernel
private theorem a102 : A 1 0 2 = (0 : ℚ) := by decide +kernel
private theorem a110 : A 1 1 0 = (0 : ℚ) := by decide +kernel
private theorem a111 : A 1 1 1 = (0 : ℚ) := by decide +kernel
private theorem a112 : A 1 1 2 = (1 : ℚ) := by decide +kernel
private theorem a120 : A 1 2 0 = (-1 : ℚ) := by decide +kernel
private theorem a121 : A 1 2 1 = (0 : ℚ) := by decide +kernel
private theorem a122 : A 1 2 2 = (-1 : ℚ) := by decide +kernel
private theorem c100 : C 1 0 0 = (0 : ℚ) := by decide +kernel
private theorem c101 : C 1 0 1 = (0 : ℚ) := by decide +kernel
private theorem c102 : C 1 0 2 = (1 : ℚ) := by decide +kernel
private theorem c110 : C 1 1 0 = (0 : ℚ) := by decide +kernel
private theorem c111 : C 1 1 1 = (-1 : ℚ) := by decide +kernel
private theorem c112 : C 1 1 2 = (-1 : ℚ) := by decide +kernel
private theorem c120 : C 1 2 0 = (0 : ℚ) := by decide +kernel
private theorem c121 : C 1 2 1 = (-1 : ℚ) := by decide +kernel
private theorem c122 : C 1 2 2 = (-1 : ℚ) := by decide +kernel
private theorem a200 : A 2 0 0 = (1 : ℚ) := by decide +kernel
private theorem a201 : A 2 0 1 = (0 : ℚ) := by decide +kernel
private theorem a202 : A 2 0 2 = (0 : ℚ) := by decide +kernel
private theorem a210 : A 2 1 0 = (-1 : ℚ) := by decide +kernel
private theorem a211 : A 2 1 1 = (0 : ℚ) := by decide +kernel
private theorem a212 : A 2 1 2 = (-1 : ℚ) := by decide +kernel
private theorem a220 : A 2 2 0 = (1 : ℚ) := by decide +kernel
private theorem a221 : A 2 2 1 = (0 : ℚ) := by decide +kernel
private theorem a222 : A 2 2 2 = (1 : ℚ) := by decide +kernel
private theorem c200 : C 2 0 0 = (0 : ℚ) := by decide +kernel
private theorem c201 : C 2 0 1 = (0 : ℚ) := by decide +kernel
private theorem c202 : C 2 0 2 = (1 : ℚ) := by decide +kernel
private theorem c210 : C 2 1 0 = (0 : ℚ) := by decide +kernel
private theorem c211 : C 2 1 1 = (0 : ℚ) := by decide +kernel
private theorem c212 : C 2 1 2 = (-1 : ℚ) := by decide +kernel
private theorem c220 : C 2 2 0 = (1 : ℚ) := by decide +kernel
private theorem c221 : C 2 2 1 = (0 : ℚ) := by decide +kernel
private theorem c222 : C 2 2 2 = (0 : ℚ) := by decide +kernel
private theorem a300 : A 3 0 0 = (0 : ℚ) := by decide +kernel
private theorem a301 : A 3 0 1 = (1 : ℚ) := by decide +kernel
private theorem a302 : A 3 0 2 = (-1 : ℚ) := by decide +kernel
private theorem a310 : A 3 1 0 = (0 : ℚ) := by decide +kernel
private theorem a311 : A 3 1 1 = (0 : ℚ) := by decide +kernel
private theorem a312 : A 3 1 2 = (0 : ℚ) := by decide +kernel
private theorem a320 : A 3 2 0 = (1 : ℚ) := by decide +kernel
private theorem a321 : A 3 2 1 = (0 : ℚ) := by decide +kernel
private theorem a322 : A 3 2 2 = (1 : ℚ) := by decide +kernel
private theorem c300 : C 3 0 0 = (0 : ℚ) := by decide +kernel
private theorem c301 : C 3 0 1 = (0 : ℚ) := by decide +kernel
private theorem c302 : C 3 0 2 = (1 : ℚ) := by decide +kernel
private theorem c310 : C 3 1 0 = (0 : ℚ) := by decide +kernel
private theorem c311 : C 3 1 1 = (0 : ℚ) := by decide +kernel
private theorem c312 : C 3 1 2 = (0 : ℚ) := by decide +kernel
private theorem c320 : C 3 2 0 = (1 : ℚ) := by decide +kernel
private theorem c321 : C 3 2 1 = (0 : ℚ) := by decide +kernel
private theorem c322 : C 3 2 2 = (1 : ℚ) := by decide +kernel
private theorem a400 : A 4 0 0 = (1 : ℚ) := by decide +kernel
private theorem a401 : A 4 0 1 = (1 : ℚ) := by decide +kernel
private theorem a402 : A 4 0 2 = (-1 : ℚ) := by decide +kernel
private theorem a410 : A 4 1 0 = (-1 : ℚ) := by decide +kernel
private theorem a411 : A 4 1 1 = (-1 : ℚ) := by decide +kernel
private theorem a412 : A 4 1 2 = (0 : ℚ) := by decide +kernel
private theorem a420 : A 4 2 0 = (-1 : ℚ) := by decide +kernel
private theorem a421 : A 4 2 1 = (-1 : ℚ) := by decide +kernel
private theorem a422 : A 4 2 2 = (1 : ℚ) := by decide +kernel
private theorem c400 : C 4 0 0 = (0 : ℚ) := by decide +kernel
private theorem c401 : C 4 0 1 = (0 : ℚ) := by decide +kernel
private theorem c402 : C 4 0 2 = (1 : ℚ) := by decide +kernel
private theorem c410 : C 4 1 0 = (0 : ℚ) := by decide +kernel
private theorem c411 : C 4 1 1 = (0 : ℚ) := by decide +kernel
private theorem c412 : C 4 1 2 = (-1 : ℚ) := by decide +kernel
private theorem c420 : C 4 2 0 = (0 : ℚ) := by decide +kernel
private theorem c421 : C 4 2 1 = (-1 : ℚ) := by decide +kernel
private theorem c422 : C 4 2 2 = (0 : ℚ) := by decide +kernel

/-- Every additional term obeying the five mixed block equations is zero at this corner. -/
theorem corner (Y X : Mat) (h : ∀ i, A i * (Y * C i) * X = 0) : X 0 0 * Y 0 0=0 := by
  let b0 := Y 0 0
  let b1 := Y 0 1
  let b2 := Y 0 2
  let b3 := Y 1 0
  let b4 := Y 1 1
  let b5 := Y 1 2
  let b6 := Y 2 0
  let b7 := Y 2 1
  let b8 := Y 2 2
  let x0 := X 0 0
  let x1 := X 1 0
  let x2 := X 2 0
  have h0 : b0*x0 + b1*x1 = 0 := by
    have v := congrArg (fun Z : Mat => Z 0 0) (h 0)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a000, a001, a002, a010, a011, a012, a020, a021, a022, c000, c001, c002, c010, c011, c012, c020, c021, c022] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h1 : b3*x0 + b4*x1 = 0 := by
    have v := congrArg (fun Z : Mat => Z 1 0) (h 0)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a000, a001, a002, a010, a011, a012, a020, a021, a022, c000, c001, c002, c010, c011, c012, c020, c021, c022] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h2 : b6*x2 - b7*x1 - b7*x2 - b8*x1 - b8*x2 = 0 := by
    have v := congrArg (fun Z : Mat => Z 1 0) (h 1)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a100, a101, a102, a110, a111, a112, a120, a121, a122, c100, c101, c102, c110, c111, c112, c120, c121, c122] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h3 : -b0*x2 + b1*x1 + b1*x2 + b2*x1 + b2*x2 - b6*x2 + b7*x1 + b7*x2 + b8*x1 + b8*x2 = 0 := by
    have v := congrArg (fun Z : Mat => Z 2 0) (h 1)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a100, a101, a102, a110, a111, a112, a120, a121, a122, c100, c101, c102, c110, c111, c112, c120, c121, c122] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h4 : b0*x2 - b1*x2 + b2*x0 = 0 := by
    have v := congrArg (fun Z : Mat => Z 0 0) (h 2)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a200, a201, a202, a210, a211, a212, a220, a221, a222, c200, c201, c202, c210, c211, c212, c220, c221, c222] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h5 : -b0*x2 + b1*x2 - b2*x0 - b6*x2 + b7*x2 - b8*x0 = 0 := by
    have v := congrArg (fun Z : Mat => Z 1 0) (h 2)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a200, a201, a202, a210, a211, a212, a220, a221, a222, c200, c201, c202, c210, c211, c212, c220, c221, c222] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h6 : b3*x2 + b5*x0 + b5*x2 - b6*x2 - b8*x0 - b8*x2 = 0 := by
    have v := congrArg (fun Z : Mat => Z 0 0) (h 3)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a300, a301, a302, a310, a311, a312, a320, a321, a322, c300, c301, c302, c310, c311, c312, c320, c321, c322] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h7 : b0*x2 + b2*x0 + b2*x2 + b6*x2 + b8*x0 + b8*x2 = 0 := by
    have v := congrArg (fun Z : Mat => Z 2 0) (h 3)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a300, a301, a302, a310, a311, a312, a320, a321, a322, c300, c301, c302, c310, c311, c312, c320, c321, c322] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h8 : b0*x2 - b1*x2 - b2*x1 + b3*x2 - b4*x2 - b5*x1 - b6*x2 + b7*x2 + b8*x1 = 0 := by
    have v := congrArg (fun Z : Mat => Z 0 0) (h 4)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a400, a401, a402, a410, a411, a412, a420, a421, a422, c400, c401, c402, c410, c411, c412, c420, c421, c422] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have h9 : -b0*x2 + b1*x2 + b2*x1 - b3*x2 + b4*x2 + b5*x1 = 0 := by
    have v := congrArg (fun Z : Mat => Z 1 0) (h 4)
    change (A _ * (Y * C _) * X) _ 0 = 0 at v
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at v
    simp only [a400, a401, a402, a410, a411, a412, a420, a421, a422, c400, c401, c402, c410, c411, c412, c420, c421, c422] at v
    norm_num at v
    dsimp [b0,b1,b2,b3,b4,b5,b6,b7,b8,x0,x1,x2]
    linear_combination v
  have cert : b0^3 * x0^4=0 := by
    linear_combination
      (b0^2*x0^3 - b0*b1*x0^2*x1 + b0*b1*x0^2*x2 - b0*b1*x0*x1^2 - 2*b0*b1*x0*x1*x2 + b0*b1*x0*x2^2 - b0*b1*x1^2*x2 - b0*b2*x0^2*x1 + b0*b2*x0^2*x2 - b0*b2*x0*x1^2 - 2*b0*b2*x0*x1*x2 + b0*b2*x0*x2^2 - b0*b2*x1^2*x2 + b0*b6*x0*x2^2 - b0*b7*x0^2*x1 + b0*b7*x0^2*x2 - b0*b7*x0*x1^2 - 2*b0*b7*x0*x1*x2 - b0*b7*x1^2*x2 - b0*b8*x0^2*x1 + b0*b8*x0^2*x2 - b0*b8*x0*x1^2 - 2*b0*b8*x0*x1*x2 + 2*b0*b8*x0*x2^2 - b0*b8*x1^2*x2 + b0*b8*x1*x2^2 + b0*b8*x2^3 + b1*b8*x0^2*x1 - b2*b7*x0^2*x1) * h0 +
      (-x0*(b0^2*x0^2 - 2*b0*b1*x0*x1 + b0*b1*x0*x2 - b0*b1*x1^2 - 2*b0*b2*x0*x1 + b0*b2*x0*x2 - b0*b2*x1^2 + b0*b6*x2^2 - 2*b0*b7*x0*x1 + b0*b7*x0*x2 - b0*b7*x1^2 - b0*b7*x2^2 - 2*b0*b8*x0*x1 + b0*b8*x0*x2 - b0*b8*x1^2 + b1*b2*x0*x1 + b1*b8*x0*x1)) * h2 +
      (b0^2*x0^2*x1 - 2*b0^2*x0*x1*x2 + b0^2*x0*x2^2 - b0^2*x1^2*x2 + b0*b1*x0^2*x1 - b0*b1*x0^2*x2 + b0*b1*x0*x1^2 + 2*b0*b1*x0*x1*x2 - b0*b1*x0*x2^2 + b0*b1*x1^2*x2 - b0*b6*x0*x2^2 + 2*b0*b7*x0^2*x1 - b0*b7*x0^2*x2 + b0*b7*x0*x1^2 + b0*b7*x0*x2^2 + 2*b0*b8*x0^2*x1 - b0*b8*x0^2*x2 + b0*b8*x0*x1^2 - b1*b8*x0^2*x1) * h3 +
      (b0^2*x0^2*x2 - 2*b0^2*x0*x1*x2 + 2*b0^2*x0*x2^2 - b0^2*x1^2*x2 + b0^2*x1*x2^2 + b0^2*x2^3 + b0*b1*x0^2*x1 - 2*b0*b6*x0*x1*x2 + b0*b6*x0*x2^2 - b0*b6*x1^2*x2 + b0*b6*x1*x2^2 + b0*b6*x2^3 + b0*b7*x0^2*x1 - b0*b7*x1*x2^2 - b0*b7*x2^3 - b1*b2*x0^2*x1 - b1*b8*x0^2*x1) * h4 +
      (-b0^2*x0^3 + 2*b0^2*x0^2*x1 - b0^2*x0^2*x2 + 4*b0^2*x0*x1^2 + b0^2*x0*x1*x2 + b0^2*x1^3 + b0^2*x1^2*x2 + b0^2*x1*x2^2 + b0^2*x2^3 + b0*b1*x0^2*x2 - b0*b1*x0*x1^2 - 2*b0*b1*x0*x1*x2 + b0*b1*x0*x2^2 - b0*b1*x1^2*x2 - b1*b2*x0^2*x1) * h5 +
      (-b0*(b0*x0^3 - 3*b0*x0^2*x1 + 2*b0*x0^2*x2 - 4*b0*x0*x1^2 - b0*x0*x1*x2 + b0*x0*x2^2 - b0*x1^3 - b0*x1^2*x2 + b1*x0^2*x1 - b1*x0^2*x2 + b1*x0*x1^2 + 2*b1*x0*x1*x2 - b1*x0*x2^2 + b1*x1^2*x2)) * h7 +
      (-b0*(b0*x0^3 + b1*x0*x2^2 + b1*x1*x2^2 + b1*x2^3)) * h8 +
      (-b0*(b0*x0^3 + b1*x0*x2^2 + b1*x1*x2^2 + b1*x2^3)) * h9
  rcases mul_eq_zero.mp cert with hb|hx
  · have : b0=0 := pow_eq_zero hb
    change x0*b0=0
    rw [this,mul_zero]
  · have : x0=0 := pow_eq_zero hx
    change x0*b0=0
    rw [this,zero_mul]

/-- Neither the number nor the ranks of the added terms is restricted here. -/
theorem no_saturated_extension {J : Type*} [Fintype J] [DecidableEq J]
    (a b c : J → Mat) (formula : Formula (Sum.elim A a) (Sum.elim B b) (Sum.elim C c))
    (tight : (∑ t, ((Sum.elim A a) t).rank) = 27) : False := by
  classical
  have missing (j : J) : a j 0 0 * b j 0 0 = 0 := by
    apply corner (b j) (a j)
    intro i
    have z := saturated_products _ _ _ formula (by simpa using tight) (Sum.inl i) (Sum.inr j)
    simpa using z
  have v := formula 0 0 0 0 1 1
  rw [Fintype.sum_sum_type] at v
  have high : (∑ i, A i 0 0 * B i 0 0 * C i 1 1) = 1 := by decide +kernel
  change (∑ i, A i 0 0 * B i 0 0 * C i 1 1) + (∑ j, a j 0 0 * b j 0 0 * c j 1 1) = _ at v
  simp [high,missing] at v

#print axioms mixed
#print axioms rank_A
#print axioms rank_B
#print axioms rank_C
#print axioms corner
#print axioms no_saturated_extension
end FiveMixedTerms
