import proofs.Antihydra.HaltingDyadic

namespace Antihydra.HaltingDyadic

open MahlerOrbit MahlerQuarter

private theorem equal_tail_step {n m : ℕ} (h : tail n=tail m) :
    evenBit n=evenBit m ∧ tail (n+1)=tail (m+1) := by
  have a := tail_step n
  have b := tail_step m
  have an := tail_bounds (n+1)
  have bm := tail_bounds (m+1)
  have bits : evenBit n=evenBit m := by
    rcases bit_cases n with hn|hn <;> rcases bit_cases m with hm|hm <;>
      simp [hn,hm] at a b ⊢ <;> linarith [an.1,an.2,bm.1,bm.2]
  refine ⟨bits,?_⟩
  rw [bits] at a
  linarith

/-- Equality of two shifted binary tails would force all subsequent digits
    to agree at that lag, contradicting arithmetic lag separation. -/
theorem no_tail_repeat (t h : ℕ) (hh : 0<h) : tail t≠tail (t+h) := by
  intro rep
  have allj (j : ℕ) : tail (t+j)=tail (t+j+h) := by
    induction j with
    | zero => simpa using rep
    | succ j ih =>
      simpa only [Nat.add_succ,show t+j+1+h=t+j+h+1 by omega] using (equal_tail_step ih).2
  let s := t+2*h+10
  obtain ⟨j,_,mismatch⟩ := both_lag_signs (h:=h) (s:=s) hh (by dsimp [s]; omega) false
  have digits := (equal_tail_step (allj (2*h+10+j))).1
  rw [show t+(2*h+10+j)=s+j by dsimp [s]; omega] at digits
  have hp (r : ℕ) : p r≤1 := by unfold p; omega
  simp [matchAt] at mismatch
  unfold evenBit at digits
  exact mismatch (by have := hp (s+j); have := hp (s+j+h); omega)

/-- The seed's parity stream gives an irrational binary real at every shift. -/
theorem tail_ne_rat (t : ℕ) (q : ℚ) : tail t≠(q:ℝ) := by
  intro eq
  have hd : 0<(q.den:ℝ) := by exact_mod_cast q.den_pos
  have integ (j : ℕ) : ∃ z : ℤ, (q.den:ℝ)*tail (t+j)=(z:ℝ) := by
    induction j with
    | zero =>
      refine ⟨q.num,?_⟩
      rw [Nat.add_zero,eq,Rat.cast_def]
      field_simp
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨2*z-(q.den:ℤ)*(evenBit (t+j):ℤ),?_⟩
      rw [Nat.add_succ]
      push_cast
      linear_combination 2*hz-(q.den:ℝ)*(tail_step (t+j))
  choose z hz using integ
  have inside (j : ℕ) : z j ∈ Set.Icc (0:ℤ) (q.den:ℤ) := by
    have en := tail_bounds (t+j)
    have lo : (0:ℝ)≤z j := by rw [←hz]; exact mul_nonneg hd.le en.1.le
    have hi : (z j:ℝ)≤q.den := by rw [←hz]; exact mul_le_of_le_one_right hd.le en.2.le
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  obtain ⟨i,j,hij,same⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem inside (Set.finite_Icc _ _)
  have h1 := hz i
  have h2 := hz j
  rw [same] at h1
  have eqtail : tail (t+i)=tail (t+j) := mul_left_cancel₀ hd.ne' (h1.trans h2.symm)
  apply no_tail_repeat (t+i) (j-i) (by omega)
  simpa only [show t+i+(j-i)=t+j by omega] using eqtail

/-- Multiplication by the dyadic credit scale preserves irrationality. -/
theorem scaled_ne_rat (t : ℕ) (q : ℚ) : scaled t≠(q:ℝ) := by
  intro h
  apply tail_ne_rat t (q/(2:ℚ)^(credit t 8))
  push_cast
  apply (eq_div_iff (by positivity : (2:ℝ)^(credit t 8)≠0)).2
  simpa only [scaled,mul_comm] using h

theorem strict_survival_bound (safe : ∀ n, ¬haltedBy n 8) (t : ℕ) : 4/7<scaled t := by
  apply lt_of_le_of_ne (survival_bound safe t)
  intro h
  apply scaled_ne_rat t (4/7)
  norm_num at h ⊢
  exact h.symm

/-- Even the upper endpoint characterizes halting, since equality there is impossible. -/
theorem halts_iff_closed_crossing {a : ℝ} (lo : 1/2≤a) (hi : a≤4/7) :
    (∃ n, haltedBy n 8) ↔ ∃ t, credit t 8=2 ∧ scaled t≤a := by
  constructor
  · intro h
    obtain ⟨t,c,s⟩ := crossing_of_halts h
    exact ⟨t,c,s.le.trans lo⟩
  · rintro ⟨t,_,s⟩
    by_contra contrary
    have := strict_survival_bound (not_exists.mp contrary) t
    linarith

/-- A crossing at any bank suffices; first failure provides one at bank two. -/
theorem halts_iff_any_closed_crossing {a : ℝ} (lo : 1/2≤a) (hi : a≤4/7) :
    (∃ n, haltedBy n 8) ↔ ∃ t, scaled t≤a := by
  constructor
  · intro h
    obtain ⟨t,_,s⟩ := (halts_iff_closed_crossing lo hi).mp h
    exact ⟨t,s⟩
  · rintro ⟨t,s⟩
    by_contra contrary
    exact (not_le_of_gt (strict_survival_bound (not_exists.mp contrary) t)) (s.trans hi)

#print axioms tail_ne_rat
#print axioms strict_survival_bound
#print axioms halts_iff_closed_crossing
#print axioms halts_iff_any_closed_crossing

end Antihydra.HaltingDyadic
