import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring

namespace MatrixProbe
open Matrix
abbrev I := Fin 3
abbrev D := I × I
abbrev J := Fin 22
abbrev S := Fin 26
variable {F : Type*} [Field F]

def IsScheme (a b c : J → I → I → F) : Prop :=
  ∀ i j x μ y ν, (if i=x then if j=y then if μ=ν then 1 else 0 else 0 else 0) =
        ∑ t, a t i j * (b t x μ * c t y ν)

def Completes (a : J → I → I → F) : Prop := ∃ b c, IsScheme a b c

abbrev N := D × I
def blk (W : Matrix D D F) : Matrix N N F := Matrix.blockDiagonal (fun _ : I => W)
def left {Z : Type*} (b : J → I → I → F) (slot : Z → J) (u : Z → I → F) :
    Matrix N Z F := fun l s => b (slot s) l.1.1 l.2 * u s l.1.2
def right {Z : Type*} (c : J → I → I → F) (slot : Z → J) (v : Z → I → F) :
    Matrix Z N F := fun s l => c (slot s) l.1.1 l.2 * v s l.1.2

def Factors {Z : Type*} [Fintype Z] (a : J → I → I → F) (W : Matrix D D F)
    (slot : Z → J) (u v : Z → I → F) : Prop :=
  ∀ t p q, (∑ i, ∑ j, W (i,p) (j,q) * a t i j) =
      ∑ s, if slot s = t then u s p * v s q else 0

theorem swap3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → F) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem amplify {Z : Type*} [Fintype Z] (a b c : J → I → I → F) (W : Matrix D D F)
    (slot : Z → J) (u v : Z → I → F) (h : IsScheme a b c) (fac : Factors a W slot u v) :
    blk W = left b slot u * right c slot v := by
    classical
    ext ⟨⟨x,p⟩,μ⟩ ⟨⟨y,q⟩,ν⟩
    change (if μ=ν then W (x,p) (y,q) else 0) = _
    calc
      _ = ∑ i, ∑ j, W (i,p) (j,q) *
          (if i=x then if j=y then if μ=ν then 1 else 0 else 0 else 0) := by
            by_cases e : μ=ν <;> simp [e, mul_ite]
      _ = ∑ t, (∑ i, ∑ j, W (i,p) (j,q) * a t i j) * (b t x μ * c t y ν) := by
            simp_rw [h _ _ _ _ _ _, Finset.mul_sum, Finset.sum_mul]
            rw [swap3]
            apply Finset.sum_congr rfl
            intro t _
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ s, (b (slot s) x μ * u s p) * (c (slot s) y ν * v s q) := by
            simp_rw [fac _ _ _, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s _
            simp [ite_mul]
            ring
      _ = _ := rfl
theorem blk_inv (W G : Matrix D D F) (inv : G*W=1) : blk G * blk W = 1 := by
    unfold blk
    rw [← Matrix.blockDiagonal_mul]
    simp_rw [inv]
    exact Matrix.blockDiagonal_one

theorem no_completion (a : J → I → I → F) (W G : Matrix D D F)
    (slot : S → J) (u v : S → I → F) (inv : G * W = 1)
    (fac : Factors a W slot u v) : ¬ Completes a := by
  rintro ⟨b,c,h⟩
  have decomp := amplify a b c W slot u v h fac
  have lower := Matrix.rank_mul_le_right (blk G) (blk W)
  rw [blk_inv W G inv, Matrix.rank_one] at lower
  have upper := (Matrix.rank_mul_le_left (left b slot u) (right c slot v)).trans
      (Matrix.rank_le_card_width (left b slot u))
  rw [← decomp] at upper
  norm_num [I,D,S,N] at lower upper
  omega

theorem dual_slots (a b c : J → I → I → F) (W G : Matrix D D F)
    (slot : N → J) (u v : N → I → F) (h : IsScheme a b c) (inv : G * W = 1)
    (fac : Factors a W slot u v) : right c slot v * (blk G * left b slot u) = 1 := by
  apply Matrix.mul_eq_one_comm.mp
  rw [Matrix.mul_assoc, ← amplify a b c W slot u v h fac, blk_inv W G inv]

def coeff (G : Matrix D D F) (v u : I → F) (x y : I) : F :=
  ∑ q, ∑ p, v q * G (y,q) (x,p) * u p

def moment (b c : J → I → I → F) (t : J) (x y : I) : F :=
  ∑ μ, b t x μ * c t y μ

set_option maxHeartbeats 3000000 in
theorem slot_equation (a b c : J → I → I → F) (W G : Matrix D D F)
    (slot : N → J) (u v : N → I → F) (h : IsScheme a b c) (inv : G * W = 1)
    (fac : Factors a W slot u v) (t : J) (s r : N) (hs : slot s=t) (hr : slot r=t) :
    (∑ x, ∑ y, coeff G (v s) (u r) x y * moment b c t x y) =
      (if s=r then 1 else 0) := by
  classical
  have dual := congrArg (fun M : Matrix N N F => M s r) (dual_slots a b c W G slot u v h inv fac)
  calc
    _ = (right c slot v * (blk G * left b slot u)) s r := by
      simp only [Matrix.mul_apply, left, right, blk, Matrix.blockDiagonal_apply, hs, hr,
        Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, coeff, moment]
      simp only [Fin.sum_univ_three]
      ring
    _ = _ := by simpa [Matrix.one_apply] using dual

theorem inconsistent {E : Type*} [Fintype E] (C : E → I → I → F) (d weights : E → F)
    (hc : ∀ x y, ∑ e, weights e * C e x y = 0) (hd : ∑ e, weights e * d e = 1)
    (m : I → I → F) (eqs : ∀ e, (∑ x, ∑ y, C e x y * m x y) = d e) : False := by
  have hz : (∑ e, weights e * d e) = 0 := by
    calc
      _ = ∑ e, ∑ x, ∑ y, weights e * (C e x y * m x y) := by simp_rw [← eqs, Finset.mul_sum]
      _ = ∑ x, ∑ y, (∑ e, weights e * C e x y) * m x y := by
          simp_rw [Finset.sum_mul, mul_assoc]
          exact (swap3 (fun x y e => weights e * (C e x y * m x y))).symm
      _ = 0 := by simp [hc]
  exact zero_ne_one (hz.symm.trans hd)

#print axioms no_completion
#print axioms slot_equation
#print axioms inconsistent
end MatrixProbe
