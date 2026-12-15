import proofs.LogRank.HereditaryParameters

/-! Size estimates for a table with independent word and address coordinates. -/

namespace LogRank.TwoStepParameters

abbrev n (m : ℕ) := 2^m
abbrev qbits (m : ℕ) := 4+2*m
abbrev q (m : ℕ) := 16*(n m)^2
abbrev jcount (m : ℕ) := q m*n m
abbrev p (m : ℕ) := qbits m*jcount m
abbrev u (m : ℕ) := p m+n m+1
abbrev rcount (m : ℕ) := 16*n m*u m
abbrev rankBits (m : ℕ) := 10+5*m

theorem n_pos (m : ℕ) : 0 < n m := Nat.two_pow_pos _
theorem q_pow (m : ℕ) : q m = 2^(qbits m) := by
  unfold q qbits n
  rw [pow_add, Nat.mul_comm 2 m, pow_mul]
  norm_num

theorem rankBits_le (m : ℕ) (hm : 6 ≤ m) : rankBits m ≤ n m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    change 10+5*(6+k+1) ≤ 2^(6+k+1)
    rw [pow_succ]
    change 10+5*(6+k) ≤ 2^(6+k) at ih
    omega

theorem width_bound (m : ℕ) (hm : 6 ≤ m) :
    rcount m + jcount m*q m ≤ 2^(rankBits m) := by
  have hq : qbits m ≤ n m := (show qbits m ≤ rankBits m by unfold qbits rankBits; omega).trans (rankBits_le m hm)
  have hn := n_pos m
  have hu : u m ≤ 18*(n m)^4 := by
    calc u m ≤ n m*jcount m+n m+1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _) _
         _ = 16*(n m)^4 + n m+1 := by unfold jcount q; ring
         _ ≤ 18*(n m)^4 := by
           have e : n m ≤ (n m)^4 := Nat.le_self_pow (by decide) _
           omega
  calc rcount m+jcount m*q m ≤ 16*n m*(18*(n m)^4)+jcount m*q m :=
         Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
       _ = 544*(n m)^5 := by unfold jcount q; ring
       _ ≤ 1024*(n m)^5 := Nat.mul_le_mul_right _ (by decide)
       _ = 2^(rankBits m) := by unfold rankBits n; rw [pow_add, Nat.mul_comm 5 m, pow_mul]; norm_num

theorem prep_bound (m : ℕ) (hm : 6 ≤ m) : rcount m+jcount m ≤ 2^(rankBits m) := by
  have hq : 0 < q m := by unfold q; have := n_pos m; positivity
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hq) _).trans (width_bound m hm)

theorem row_bounds (m t T A : ℕ) (ht : 2*t ≤ n m)
    (hT : 2^(8*u m) ≤ 2^(n m)*T) (hA : A ≤ 2^(8*u m)*2^(p m)) :
    2*t*2^(6*u m) ≤ T ∧ 2^(n m)*(A+1) ≤ (2^(6*u m))^2 := by
  have un : n m ≤ u m := by unfold u; omega
  have pu : p m < u m := by unfold u; omega
  have room : 2*t ≤ 2^(u m) := ht.trans (un.trans Nat.lt_two_pow_self.le)
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := 2^(n m)) _ (by positivity)
    apply le_trans _ hT
    calc 2^(n m)*(2*t*2^(6*u m)) ≤ 2^(n m)*(2^(u m)*2^(6*u m)) :=
           Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room)
         _ = 2^(n m+(u m+6*u m)) := by simp only [pow_add]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · have pos : 0 < 2^(8*u m)*2^(p m) := by positivity
    have e : A+1 ≤ 2*(2^(8*u m)*2^(p m)) := by omega
    calc 2^(n m)*(A+1) ≤ 2^(n m)*(2*(2^(8*u m)*2^(p m))) := Nat.mul_le_mul_left _ e
         _ = 2^(n m+(1+(8*u m+p m))) := by simp only [pow_add,pow_one]
         _ ≤ 2^(6*u m+6*u m) := Nat.pow_le_pow_right (by decide) (by omega)
         _ = _ := by rw [pow_add, pow_two]

theorem col_bounds (m t A : ℕ) (hm : 6 ≤ m) (ht : 2*t ≤ n m)
    (hA : A ≤ rcount m+jcount m*2^(8*n m)) :
    2*t*2^(6*n m) ≤ 2^(8*n m) ∧ 2^(n m)*(A+1) ≤ (2^(6*n m))^2 := by
  have hn := n_pos m
  have prep := (prep_bound m hm).trans (Nat.pow_le_pow_right (by decide) (rankBits_le m hm))
  have power : 0 < 2^(8*n m) := by positivity
  constructor
  · calc 2*t*2^(6*n m) ≤ 2^(n m)*2^(6*n m) := Nat.mul_le_mul_right _ (ht.trans Nat.lt_two_pow_self.le)
         _ = 2^(n m+6*n m) := (pow_add ..).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · have cap : A ≤ 2^(n m+8*n m) := by
      calc A ≤ rcount m+jcount m*2^(8*n m) := hA
           _ ≤ (rcount m+jcount m)*2^(8*n m) := by rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ power) _
           _ ≤ 2^(n m)*2^(8*n m) := Nat.mul_le_mul_right _ prep
           _ = _ := (pow_add ..).symm
    have pos : 0 < 2^(n m+8*n m) := by positivity
    calc 2^(n m)*(A+1) ≤ 2^(n m)*(2*2^(n m+8*n m)) := Nat.mul_le_mul_left _ (by omega)
         _ = 2^(n m+(1+(n m+8*n m))) := by simp only [pow_add, pow_one]
         _ ≤ 2^(6*n m+6*n m) := Nat.pow_le_pow_right (by decide) (by omega)
         _ = _ := by rw [pow_add,pow_two]

end LogRank.TwoStepParameters
