import proofs.LogRank.SparsePivotDescent
import Mathlib.Data.Complex.ExponentialBounds

/-! A dyadic bound for the pivot argument. The logarithmic cost of
a half-column zero rectangle is linear in support density times rank. -/

namespace LogRank.SparsePivotExponent

open Finset Matrix

theorem dyadic (a d r k : ℕ) (pos : 0<d) (sparse : 8*a≤d) (budget : 16*a*r≤k*d) :
    d^r≤2^k*(d-4*a)^r := by
  have dp : (0:ℝ)<d := by exact_mod_cast pos
  have small : (8:ℝ)*a≤d := by exact_mod_cast sparse
  have fit : (16:ℝ)*a*r≤(k:ℝ)*d := by exact_mod_cast budget
  have live : (0:ℝ)<d-4*a := by linarith
  have first : (d:ℝ)/(d-4*a)≤1+8*a/d := by
    apply (div_le_iff₀ live).mpr
    rw [show (1:ℝ)+8*a/d=(d+8*a)/d by field_simp]
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    nlinarith [mul_nonneg (show (0:ℝ)≤a by positivity) (sub_nonneg.mpr small)]
  have two : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have scaled : (r:ℝ)*(8*a/d)≤k*(Real.log 2) := by
    calc
      _ = ((8:ℝ)*a*r)/d := by ring
      _ ≤ (k:ℝ)*(1/2) := (div_le_iff₀ dp).mpr (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left two (Nat.cast_nonneg _)
  have bound : ((d:ℝ)/(d-4*a))^r≤(2:ℝ)^k := calc
    _ ≤ (Real.exp (8*a/d))^r := pow_le_pow_left₀ (div_nonneg dp.le live.le)
      (first.trans (by linarith [Real.add_one_le_exp (8*(a:ℝ)/d)])) r
    _ = Real.exp ((r:ℝ)*(8*a/d)) := (Real.exp_nat_mul ..).symm
    _ ≤ Real.exp ((k:ℝ)*Real.log 2) := Real.exp_le_exp.mpr scaled
    _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [div_pow] at bound
  have realBound := (div_le_iff₀ (pow_pos live r)).mp bound
  exact_mod_cast (show ((d^r:ℕ):ℝ)≤((2^k*(d-4*a)^r:ℕ):ℝ) by
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 4*a≤d)] using realBound)

theorem corner {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [DecidableEq K]
    (M : Matrix X Y K) (a d r k : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (density : d*(∑ x,SparsePivotDescent.degree M x)≤a*(Fintype.card X*Fintype.card Y))
    (rank : M.rank≤r) (budget : 16*a*r≤k*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2^(k+1)*L.card ∧ Fintype.card Y≤2*Q.card ∧
      ∀ x∈L,∀ y∈Q,M x y=0 := by
  obtain ⟨L,Q,rows,cols,zero⟩ := SparsePivotDescent.corner M a d r density rank
  have live : 0<(d-4*a)^r := Nat.pow_pos (by omega : 0<d-4*a)
  refine ⟨L,Q,Nat.le_of_mul_le_mul_left (c:=(d-4*a)^r) (rows.trans ?_) live,cols,zero⟩
  calc
    _ ≤ 2*(2^k*(d-4*a)^r)*L.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (dyadic a d r k pos sparse budget))
    _ = _ := by rw [pow_succ]; ring

end LogRank.SparsePivotExponent
