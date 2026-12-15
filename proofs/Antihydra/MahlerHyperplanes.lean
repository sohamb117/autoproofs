import proofs.Antihydra.MahlerMatching

namespace Antihydra.MahlerMatching

private theorem isolate_first {a : ℤ} {n j : ℕ} (h : (2:ℤ)^n ∣ a*(3:ℤ)^j) :
    2^n ∣ a.natAbs := by
  have z := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_pow,Int.natAbs_mul] at z
  change 2^n ∣ a.natAbs * 3^j at z
  exact (((by decide : Nat.Coprime 2 3).pow_left n).pow_right j).dvd_of_dvd_mul_right z

private theorem mul_form_abs (a b : ℤ) (u v : ℕ) (e : a*u+b*v=0) :
    a.natAbs*u = b.natAbs*v := by
  have eq : a*(u:ℤ) = -(b*(v:ℤ)) := by omega
  simpa only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] using congrArg Int.natAbs eq

private theorem lag_growth (m : ℕ) : (m+2)*2^m ≤ 2*3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h := Nat.pow_le_pow_left (by decide : 2 ≤ 3) m
    rw [pow_succ,pow_succ]
    nlinarith only [ih,h]

/-- A nonzero rational hyperplane, after clearing denominators, can contain
    the three coordinates only at lags bounded by its first two coefficients. -/
theorem plane_lag {i m k : ℕ} (hm : 0 < m) (h : Match i (i+m) k)
    {a b c : ℤ} (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (eq : a*(firstCoord (i+m):ℤ)+b*(secondCoord i m:ℤ)+c*(thirdCoord i (i+m):ℤ)=0) :
    m ≤ a.natAbs + 2*b.natAbs := by
  have vd := matching_dvd (show i ≤ i+m by omega) h
  have vd' : 2^m ∣ thirdCoord i (i+m) :=
    (pow_dvd_pow 2 (show m ≤ i+m+k by omega)).trans vd
  have vz : (2:ℤ)^m ∣ (thirdCoord i (i+m):ℤ) := by exact_mod_cast vd'
  by_cases ha : a=0
  · subst a
    simp only [zero_mul,zero_add] at eq
    have absEq := mul_form_abs b c (secondCoord i m) (thirdCoord i (i+m)) eq
    have vb : 0 < secondCoord i m := by unfold secondCoord; positivity
    have hc : c ≠ 0 := by
      intro z
      subst c
      simp only [zero_mul,add_zero,mul_eq_zero] at eq
      rcases eq with z | z
      · tauto
      · exact (Nat.cast_ne_zero.mpr vb.ne') z
    have left := (third_bounds (i:=i) hm).1
    have u : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
    have val : firstCoord (i+m) ≤ b.natAbs*secondCoord i m :=
      left.trans (absEq ▸ (by simpa using Nat.mul_le_mul_right (thirdCoord i (i+m)) u))
    unfold firstCoord secondCoord at val
    rw [pow_add,mul_left_comm] at val
    have cval : 3^m ≤ b.natAbs*2^m := by
      exact Nat.le_of_mul_le_mul_left val (by positivity)
    have len : (m+2)*2^m ≤ (2*b.natAbs)*2^m :=
      (lag_growth m).trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 cval)
    have bounded := Nat.le_of_mul_le_mul_right len (by positivity : 0 < 2^m)
    omega
  · have vb : (2:ℤ)^m ∣ (secondCoord i m:ℤ) := by
      simp only [secondCoord,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact dvd_mul_left _ _
    have sum := dvd_add (dvd_mul_of_dvd_right vb b) (dvd_mul_of_dvd_right vz c)
    have ae : a*(firstCoord (i+m):ℤ) = -(b*(secondCoord i m:ℤ)+c*(thirdCoord i (i+m):ℤ)) := by omega
    have v : (2:ℤ)^m ∣ a*(3:ℤ)^(i+m) := by
      simpa only [firstCoord,Nat.cast_pow,Nat.cast_ofNat] using (ae ▸ dvd_neg.mpr sum : (2:ℤ)^m ∣ a*(firstCoord (i+m):ℤ))
    have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (isolate_first v)
    have := Nat.lt_two_pow_self (n:=m)
    omega

/-- For one lag, a nonzero rational line in the two coordinates provides
    a bound on the second start, again by divisibility of its coefficient. -/
theorem line_second_start {i m k : ℕ} (hm : 0 < m) (h : Match i (i+m) k)
    {a b : ℤ} (nz : a ≠ 0 ∨ b ≠ 0)
    (eq : a*(firstCoord (i+m):ℤ)+b*(thirdCoord i (i+m):ℤ)=0) :
    i+m ≤ a.natAbs := by
  have zz : 0 < thirdCoord i (i+m) := lt_of_lt_of_le
    (by unfold firstCoord; positivity) (third_bounds hm).1
  have ha : a≠0 := by
    intro z
    subst a
    simp only [zero_mul,zero_add,mul_eq_zero] at eq
    rcases eq with z | z
    · tauto
    · exact (Nat.cast_ne_zero.mpr zz.ne') z
  have vd := matching_dvd (show i ≤ i+m by omega) h
  have vz : (2:ℤ)^(i+m+k) ∣ (thirdCoord i (i+m):ℤ) := by exact_mod_cast vd
  have ae : a*(firstCoord (i+m):ℤ) = -(b*(thirdCoord i (i+m):ℤ)) := by omega
  have v : (2:ℤ)^(i+m+k) ∣ a*(3:ℤ)^(i+m) := by
    simpa only [firstCoord,Nat.cast_pow,Nat.cast_ofNat] using (ae ▸ dvd_neg.mpr (dvd_mul_of_dvd_right vz b) : (2:ℤ)^(i+m+k) ∣ a*(firstCoord (i+m):ℤ))
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (isolate_first v)
  have := Nat.lt_two_pow_self (n:=i+m+k)
  omega

#print axioms plane_lag
#print axioms line_second_start

end Antihydra.MahlerMatching
