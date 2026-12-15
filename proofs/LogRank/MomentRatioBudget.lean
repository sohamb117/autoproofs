import Mathlib.Tactic

/-! A crossed decrease in matrix rank and moment rank makes the sum of
two child potentials bounded by the parent potential. All inequalities
hold directly in the natural numbers. -/

namespace LogRank.MomentRatioBudget

/-- An integer Bernoulli bound, with no divisions at the endpoints. -/
theorem bernoulli (u b t : ℕ) (sum_le : u+b ≤ t) (k : ℕ) :
    u^k*(t+k*b) ≤ t*t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have shift : u*(t+(k+1)*b) ≤ t*(t+k*b) := calc
      _ = u*(t+k*b) + u*b := by ring
      _ ≤ u*(t+k*b) + (t+k*b)*b := Nat.add_le_add_left (Nat.mul_le_mul_right b (by omega)) _
      _ = (u+b)*(t+k*b) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ sum_le
    calc u^(k+1)*(t+(k+1)*b) = u^k*(u*(t+(k+1)*b)) := by rw [pow_succ]; ring
         _ ≤ u^k*(t*(t+k*b)) := Nat.mul_le_mul_left _ shift
         _ = t*(u^k*(t+k*b)) := by ring
         _ ≤ t*(t*t^k) := Nat.mul_le_mul_left _ ih
         _ = t*t^(k+1) := by rw [pow_succ]; ring

private theorem one_side (K r t b u : ℕ) (positive : 0<K) (bound : b≤r)
    (shrink : u+b≤t) (ratio : t≤K*r) :
    b*t^K + 2*r*u^K ≤ 2*r*t^K := by
  let gap := t^K-u^K
  have monotone : u^K ≤ t^K := Nat.pow_le_pow_left (by omega) _
  have back : u^K+gap = t^K := Nat.add_sub_of_le monotone
  have power := bernoulli u b t shrink K
  rw [←back] at power
  have scaled : K*(b*u^K) ≤ t*gap := by nlinarith only [power]
  have cancel : b*u^K ≤ r*gap := by
    apply Nat.le_of_mul_le_mul_left (c:=K) _ positive
    calc K*(b*u^K) ≤ t*gap := scaled
         _ ≤ (K*r)*gap := Nat.mul_le_mul_right _ ratio
         _ = K*(r*gap) := Nat.mul_assoc .. 
  rw [←back]
  nlinarith only [cancel,Nat.mul_le_mul_right gap bound]

/-- Suppose the children have rank parameters (a,u) and (b,v), and the
parent has parameters (r,t). Each child's decrease in the second
parameter pays for the other child's first parameter. -/
theorem budget (K r t a b u v : ℕ) (positive : 0<K) (rank_positive : 0<r)
    (left_le : a≤r) (right_le : b≤r) (left_loss : u+b≤t) (right_loss : v+a≤t)
    (ratio : t≤K*r) : a*u^K+b*v^K ≤ r*t^K := by
  have first := Nat.mul_le_mul_left a (one_side K r t b u positive right_le left_loss ratio)
  have second := Nat.mul_le_mul_left b (one_side K r t a v positive left_le right_loss ratio)
  have overlap : r*a+r*b ≤ r*r+a*b := by
    zify at left_le right_le ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr left_le) (sub_nonneg.mpr right_le)]
  have total := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (t^K) overlap)
  apply Nat.le_of_mul_le_mul_left (c:=2*r) _ (by omega)
  nlinarith only [first,second,total]

end LogRank.MomentRatioBudget
