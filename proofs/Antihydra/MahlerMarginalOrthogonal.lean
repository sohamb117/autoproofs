import proofs.Antihydra.Proof
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

namespace Antihydra.MahlerMarginalOrthogonal

open Finset

/-- Shifting a centered dyadic price along the height recurrence raises its
    antisymmetry to the next dyadic levels. -/
theorem transported {a : ℕ→ℤ} {m : ℕ}
    (period : ∀ h v, a (h+2*m*v)=a h)
    (flip : ∀ h, a (h+m) = -a h) (j h : ℕ) :
    a (height j (h+2^j*m)) = -a (height j h) := by
  have odd : (3:ℕ)^j%2=1 := by simp [Nat.pow_mod]
  have power : (3:ℕ)^j=1+2*(3^j/2) := by omega
  rw [(lift j h m).1,power]
  rw [show height j h+(1+2*(3^j/2))*m = (height j h+m)+2*m*(3^j/2) by ring,
      period,flip]

theorem transported_period {a : ℕ→ℤ} {m : ℕ}
    (period : ∀ h v, a (h+2*m*v)=a h) (j h v : ℕ) :
    a (height j (h+2*(2^j*m)*v))=a (height j h) := by
  rw [show 2*(2^j*m)*v=2^j*(2*m*v) by ring,(lift j h _).1]
  rw [show height j h+3^j*(2*m*v)=height j h+2*m*(3^j*v) by ring,period]

/-- The translated functions have exactly zero mutual inner product over
    the full period of the later one. No independence is assumed. -/
theorem orthogonal {a : ℕ→ℤ} {m : ℕ}
    (period : ∀ h v, a (h+2*m*v)=a h)
    (flip : ∀ h, a (h+m) = -a h) {i j : ℕ} (before : i<j) :
    ∑ r ∈ range (2*(2^j*m)), a (height i r)*a (height j r)=0 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  have scale : 2^j*m=2*(2^i*m)*2^d := by rw [hd,pow_add,pow_succ]; ring
  rw [two_mul,sum_range_add]
  have cancel (r : ℕ) : a (height i (2^j*m+r))*a (height j (2^j*m+r)) =
      -(a (height i r)*a (height j r)) := by
    rw [Nat.add_comm (2^j*m) r,transported period flip]
    conv => lhs; lhs; rw [scale]
    rw [transported_period period,mul_neg]
  simp_rw [cancel]
  rw [sum_neg_distrib,add_neg_cancel]

/-- A single dyadic level of collision surplus controls its signed price. -/
theorem collision_step (m : ℕ) (d left right : ℕ→ℝ) :
    (∑ r ∈ range m, d r*(left r-right r))^2 ≤
      (∑ r ∈ range m, (d r)^2) *
      (2*(∑ r ∈ range m, ((left r)^2+(right r)^2))-
          ∑ r ∈ range m, (left r+right r)^2) := by
  have e (r : ℕ) : (left r-right r)^2=2*((left r)^2+(right r)^2)-(left r+right r)^2 := by ring
  have h := sum_mul_sq_le_sq_mul_sq (range m) d (fun r => left r-right r)
  simpa only [e,sum_sub_distrib,←mul_sum] using h

#print axioms transported
#print axioms orthogonal
#print axioms collision_step

end Antihydra.MahlerMarginalOrthogonal
