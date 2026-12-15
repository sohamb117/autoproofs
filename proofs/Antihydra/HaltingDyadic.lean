import proofs.Antihydra.HaltingResidual

namespace Antihydra.HaltingDyadic

open MahlerOrbit MahlerQuarter
open private credit_step from proofs.Antihydra.HaltingResidual

private noncomputable def term (t j : ℕ) : ℝ := (evenBit (t+j):ℝ)*(1/2:ℝ)^j

/-- The real with the seed's successive even-height indicators as binary digits. -/
noncomputable def tail (t : ℕ) : ℝ := (1/2:ℝ)*∑' j, term t j

private theorem term_nonneg (t j : ℕ) : 0≤term t j := by unfold term; positivity

private theorem term_le (t j : ℕ) : term t j≤(1/2:ℝ)^j := by
  unfold term
  apply mul_le_of_le_one_left (by positivity)
  rcases bit_cases (t+j) with h|h <;> simp [h]

private theorem geom : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem term_sum (t : ℕ) : Summable (term t) :=
  Summable.of_nonneg_of_le (term_nonneg t) (term_le t) geom

theorem tail_bounds (t : ℕ) : 0<tail t ∧ tail t<1 := by
  obtain ⟨⟨i,he⟩,⟨j,ho⟩⟩ := both_parities t
  have pos := (term_sum t).tsum_pos (term_nonneg t) i (by simp [term,evenBit,he])
  have lt := Summable.tsum_lt_tsum (term_le t)
    (show term t j < (1/2:ℝ)^j by simp [term,evenBit,ho]) (term_sum t) geom
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)] at lt
  unfold tail
  constructor <;> linarith

theorem tail_step (t : ℕ) : 2*tail t=(evenBit t:ℝ)+tail (t+1) := by
  have shift (j : ℕ) : term t (j+1)=(1/2:ℝ)*term (t+1) j := by
    unfold term
    rw [show t+(j+1)=t+1+j by omega,pow_succ]
    ring
  have h := (term_sum t).tsum_eq_zero_add
  simp only [shift,tsum_mul_left] at h
  simpa only [term,Nat.add_zero,pow_zero,mul_one] using
    (show 2*tail t=term t 0+tail (t+1) by unfold tail; linarith)

noncomputable def scaled (t : ℕ) : ℝ := (2:ℝ)^(credit t 8)*tail t

/-- The gap to the binary value of the least solvent continuation. -/
noncomputable def gap (t : ℕ) : ℝ := (4/7)*(2:ℝ)^(-credit t 8)-tail t

private theorem gap_grows (n : ℕ) (hc : 0≤credit n 8) : 2*gap n≤gap (n+1) := by
  have h := tail_step n
  have w : (2:ℝ)^(-credit n 8)≤1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have scale (k : ℤ) : (2:ℝ)^(-(credit n 8+k))=(2:ℝ)^(-credit n 8)*(2:ℝ)^(-k) := by
    rw [neg_add,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  rcases bit_cases n with e|e
  · simp only [e,Nat.cast_zero,zero_add] at h
    unfold gap
    rw [credit_step,e,if_neg (by decide),scale]
    norm_num
    linarith
  · simp only [e,Nat.cast_one] at h
    unfold gap
    rw [credit_step,if_pos e,scale]
    norm_num at w ⊢
    linarith

/-- If the orbit survives through t+m, the positive gap at t is less than
    (4/7) times 2^(-m). This is a finite bound at actual seed times. -/
theorem finite_gap_bound (t m : ℕ) (safe : ¬haltedBy (t+m) 8) :
    (2:ℝ)^m*gap t<4/7 := by
  have cn (k : ℕ) (hk : k≤t+m) : 0≤credit k 8 := le_of_not_gt (fun a => safe ⟨k,hk,a⟩)
  have grow (j : ℕ) (hj : j≤m) : (2:ℝ)^j*gap t≤gap (t+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have before := ih (by omega)
      have after := gap_grows (t+j) (cn _ (by omega))
      rw [pow_succ,Nat.add_succ]
      linarith
  have w : (2:ℝ)^(-credit (t+m) 8)≤1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (neg_nonpos.mpr (cn _ le_rfl))
  refine (grow m le_rfl).trans_lt ?_
  unfold gap
  linarith [(tail_bounds (t+m)).1]

/-- Positive dyadic gaps provide explicit absolute halting deadlines. -/
theorem halts_by_of_gap {t m : ℕ} (crossing : 4/7≤(2:ℝ)^m*gap t) : haltedBy (t+m) 8 := by
  by_contra safe
  exact (not_le_of_gt (finite_gap_bound t m safe)) crossing

/-- Solvency forces every scaled dyadic tail above the periodic boundary. -/
theorem survival_bound (safe : ∀ n, ¬haltedBy n 8) (t : ℕ) : 4/7≤scaled t := by
  have harmless : gap t≤0 := by
    by_contra! pos
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((4/7)/gap t) (by norm_num : 1<(2:ℝ))
    exact safe (t+m) (halts_by_of_gap ((div_lt_iff₀ pos).mp hm).le)
  have prod : (2:ℝ)^(credit t 8)*(2:ℝ)^(-credit t 8)=1 := by
    rw [←zpow_add₀ (by norm_num : (2:ℝ)≠0)]
    simp
  have h := mul_nonpos_of_nonneg_of_nonpos (show 0≤(2:ℝ)^(credit t 8) by positivity) harmless
  unfold gap at h
  unfold scaled
  nlinarith only [h,prod]

/-- The final three digits at first failure are all zero, starting at credit two. -/
theorem terminal_three (halt : ∃ n, haltedBy n 8) :
    ∃ t, credit t 8=2 ∧ evenBit t=0 ∧ evenBit (t+1)=0 ∧ evenBit (t+2)=0 := by
  classical
  obtain ⟨m,n,_,hn⟩ := halt
  let witness : ∃ k, credit k 8<0 := ⟨n,hn⟩
  let u := Nat.find witness
  have bad : credit u 8<0 := Nat.find_spec witness
  have prev (j : ℕ) (h : j<u) : 0≤credit j 8 := le_of_not_gt (Nat.find_min witness h)
  have hu : 3≤u := by
    by_contra! hh
    have opts : u=0 ∨ u=1 ∨ u=2 := by omega
    rcases opts with h|h|h <;> rw [h] at bad <;> norm_num [credit,height] at bad
  let t := u-3
  have last : u=t+3 := by dsimp [t]; omega
  have s0 := prev t (by omega)
  have s1 := prev (t+1) (by omega)
  have s2 := prev (t+2) (by omega)
  rw [last] at bad
  have q0 := credit_step t
  have q1 := credit_step (t+1)
  have q2 := credit_step (t+2)
  rw [show t+1+1=t+2 by omega] at q1
  rw [show t+2+1=t+3 by omega] at q2
  rcases bit_cases t with e0|e0 <;> rcases bit_cases (t+1) with e1|e1 <;>
    rcases bit_cases (t+2) with e2|e2 <;>
    simp only [e0,e1,e2,if_pos,if_false,Nat.zero_ne_one] at q0 q1 q2 <;>
    first | omega | exact ⟨t,by omega,e0,e1,e2⟩

/-- First failure forces a strictly sub-half tail while two credits remain. -/
theorem crossing_of_halts (halt : ∃ n, haltedBy n 8) :
    ∃ t, credit t 8=2 ∧ scaled t<1/2 := by
  obtain ⟨t,c,e0,e1,e2⟩ := terminal_three halt
  have h0 := tail_step t
  have h1 := tail_step (t+1)
  have h2 := tail_step (t+2)
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  have ht := (tail_bounds (t+3)).2
  refine ⟨t,c,?_⟩
  unfold scaled
  rw [c]
  norm_num at h0 h1 h2 ⊢
  linarith

/-- Each threshold in the indicated gap characterizes genuine seed-8 halting. -/
theorem halts_iff_crossing {a : ℝ} (lo : 1/2≤a) (hi : a<4/7) :
    (∃ n, haltedBy n 8) ↔ ∃ t, credit t 8=2 ∧ scaled t≤a := by
  constructor
  · intro h
    obtain ⟨t,c,s⟩ := crossing_of_halts h
    exact ⟨t,c,s.le.trans lo⟩
  · rintro ⟨t,_,s⟩
    by_contra contrary
    have := survival_bound (not_exists.mp contrary) t
    linarith

theorem halts_iff_crossing_above_bank {a : ℝ} (lo : 1/2≤a) (hi : a<4/7) :
    (∃ n, haltedBy n 8) ↔ ∃ t, 2≤credit t 8 ∧ scaled t≤a := by
  constructor
  · intro h
    obtain ⟨t,c,s⟩ := crossing_of_halts h
    exact ⟨t,c.ge,s.le.trans lo⟩
  · rintro ⟨t,_,s⟩
    by_contra contrary
    have := survival_bound (not_exists.mp contrary) t
    linarith

#print axioms halts_by_of_gap
#print axioms survival_bound
#print axioms halts_iff_crossing
#print axioms halts_iff_crossing_above_bank

end Antihydra.HaltingDyadic
