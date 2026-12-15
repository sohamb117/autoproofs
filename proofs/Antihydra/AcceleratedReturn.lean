import proofs.Antihydra.OrbitWindow
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Antihydra.AcceleratedReturn

/-- The shifted height map on y = h-1. -/
def Z (y : ℕ) := (3*y+y%2)/2

/-- Number of halving steps from an odd shifted height through the next odd height. -/
def depth (u : ℕ) := padicValNat 2 (3*u+1)

def oddPart (u : ℕ) := (3*u+1) / 2^(depth u)

def ret (u : ℕ) := 3^(depth u-1)*oddPart u

theorem factor (u : ℕ) : 3*u+1 = 2^(depth u)*oddPart u :=
  (Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=2) (n:=3*u+1))).symm

theorem depth_pos {u : ℕ} (hu : u%2 = 1) : 0 < depth u := by
  have h : 2^1 ∣ 3*u+1 := by simpa using (show 2 ∣ 3*u+1 by omega)
  exact (padicValNat_dvd_iff_le (p:=2) (by omega : 3*u+1 ≠ 0)).mp h

theorem oddPart_pos (u : ℕ) : 0 < oddPart u := by
  by_contra! h
  have hf := factor u
  rw [show oddPart u = 0 by omega,Nat.mul_zero] at hf
  omega

theorem oddPart_odd (u : ℕ) : oddPart u % 2 = 1 := by
  have h : ¬2 ∣ oddPart u := by
    rintro ⟨v,hv⟩
    apply pow_succ_padicValNat_not_dvd (p:=2) (by omega : 3*u+1 ≠ 0)
    exact ⟨v,by change 3*u+1 = 2^(depth u+1)*v; rw [factor u,hv,pow_succ]; ring⟩
  omega

theorem oddPart_not_three (u : ℕ) : ¬3 ∣ oddPart u := by
  intro h
  have hs : 3 ∣ 3*u+1 := (factor u) ▸ dvd_mul_of_dvd_right h _
  omega

theorem ret_pos (u : ℕ) : 0 < ret u :=
  Nat.mul_pos (by positivity) (oddPart_pos u)

theorem ret_odd (u : ℕ) : ret u % 2 = 1 := by
  have hp : 3^(depth u-1)%2 = 1 := by simp [Nat.pow_mod]
  rw [ret,Nat.mul_mod,hp,oddPart_odd]

theorem ret_valuation (u : ℕ) : padicValNat 3 (ret u) = depth u-1 := by
  rw [ret,padicValNat.mul (by positivity) (oddPart_pos u).ne',padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (oddPart_not_three u),Nat.add_zero]

theorem Z_double (v : ℕ) : Z (2*v) = 3*v := by unfold Z; omega

/-- Closed form for every intermediate and final state of the odd-to-odd block. -/
theorem iterate_formula {u : ℕ} (hu : u%2 = 1) (l : ℕ) (hl : l+1 ≤ depth u) :
    Z^[l+1] u = 3^l * 2^(depth u-(l+1)) * oddPart u := by
  induction l with
  | zero =>
    change (3*u+u%2)/2 = _
    rw [hu]
    have poweq : 2^(depth u) = 2^(depth u-1)*2 := by
      conv_lhs => rw [show depth u = (depth u-1)+1 by omega,pow_succ]
    have eq : 3*u+1 = 2*(2^(depth u-1)*oddPart u) := by rw [factor u,poweq]; ring
    rw [eq]
    simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have poweq : 2^(depth u-(l+1)) = 2^(depth u-(l+2))*2 := by
      rw [show depth u-(l+1) = (depth u-(l+2))+1 by omega,pow_succ]
    rw [poweq,show 3^l*(2^(depth u-(l+2))*2)*oddPart u =
      2*(3^l*2^(depth u-(l+2))*oddPart u) by ring,Z_double,pow_succ (3:ℕ) l]
    ring

theorem iterate_depth {u : ℕ} (hu : u%2 = 1) : Z^[depth u] u = ret u := by
  have hd := depth_pos hu
  have eq : (depth u-1)+1 = depth u := by omega
  have h := iterate_formula hu (depth u-1) (by omega)
  simpa [eq,ret] using h

theorem iterate_even {u j : ℕ} (hu : u%2 = 1) (hj : 0 < j) (hlt : j < depth u) :
    Z^[j] u % 2 = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [iterate_formula hu _ (by omega)]
  have hp : 2 ∣ 2^(depth u-(l+1)) := dvd_pow_self _ (by omega)
  have hd := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp (3^l)) (oddPart u)
  exact Nat.mod_eq_zero_of_dvd hd

#print axioms iterate_depth
#print axioms iterate_even
#print axioms ret_valuation

end Antihydra.AcceleratedReturn
