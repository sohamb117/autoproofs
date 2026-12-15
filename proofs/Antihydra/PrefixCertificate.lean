import proofs.Antihydra.Proof
import Mathlib.Data.Nat.ModEq

namespace Antihydra.PrefixCertificate

/-- A block's final height, final credit and a lower bound for every prefix credit. -/
structure Block where
  last : ℕ
  change : ℤ
  floor : ℤ

private def Valid (n x : ℕ) (b : Block) : Prop :=
  height n x = b.last ∧ credit n x = b.change ∧ ∀ i ≤ n, b.floor ≤ credit i x

private theorem add_steps (n m x : ℕ) :
    height (n+m) x = height m (height n x) ∧
    credit (n+m) x = credit n x + credit m (height n x) := by
  induction m with
  | zero => simp [height,credit]
  | succ m ih =>
    change (3 * height (n+m) x / 2 = 3 * height m (height n x) / 2) ∧
      credit (n+m) x + (if height (n+m) x % 2 = 0 then 2 else -1) =
        credit n x + (credit m (height n x) +
          (if height m (height n x) % 2 = 0 then 2 else -1))
    rw [ih.1, ih.2, Int.add_assoc]
    exact ⟨rfl,rfl⟩

private def one (x : ℕ) : Block :=
  let c : ℤ := if x % 2 = 0 then 2 else -1
  ⟨3*x/2, c, min 0 c⟩

private theorem valid_one (x : ℕ) : Valid 1 x (one x) := by
  refine ⟨rfl,by simp [credit,height,one],?_⟩
  intro i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · exact min_le_left _ _
  · simp [one,credit,height]

private def join (a b : Block) : Block :=
  ⟨b.last, a.change+b.change, min a.floor (a.change+b.floor)⟩

private theorem valid_join {m n x : ℕ} {a b : Block}
    (ha : Valid m x a) (hb : Valid n a.last b) : Valid (m+n) x (join a b) := by
  obtain ⟨hl,hc,hs⟩ := ha
  obtain ⟨hl',hc',hs'⟩ := hb
  obtain ⟨hlm,hcm⟩ := add_steps m n x
  rw [hl,hl'] at hlm
  rw [hl,hc,hc'] at hcm
  refine ⟨hlm,hcm,?_⟩
  intro t ht
  by_cases h : t ≤ m
  · exact (min_le_left _ _).trans (hs t h)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ t by omega)
    rw [(add_steps m j x).2,hl,hc]
    exact (min_le_right _ _).trans (Int.add_le_add_left (hs' j (by omega)) _)

private def liftBlock (n q : ℕ) (b : Block) : Block :=
  {b with last := b.last+3^n*q}

private theorem valid_lift {n r : ℕ} {b : Block} (q : ℕ) (hb : Valid n r b) :
    Valid n (r+2^n*q) (liftBlock n q b) := by
  obtain ⟨hl,hc,hs⟩ := hb
  obtain ⟨hl',hc'⟩ := lift n r q
  rw [hl] at hl'
  rw [hc] at hc'
  refine ⟨hl',hc',?_⟩
  intro t ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add,Nat.mul_assoc,(lift t r (2^k*q)).2]
  exact hs t (by omega)

private def limited (f : ℕ → Block) (n x : ℕ) : Block :=
  liftBlock n (x / 2^n) (f (x % 2^n))

private theorem valid_limited {f : ℕ → Block} {n : ℕ} (h : ∀ r, Valid n r (f r))
    (x : ℕ) : Valid n x (limited f n x) := by
  have hl := valid_lift (x / 2^n) (h (x % 2^n))
  rwa [Nat.mod_add_div] at hl

/-- Evaluate a block of length 2^e. Each subblock sees only the low bits
    relevant for its parities; its full terminal height is then recovered. -/
def evaluate : ℕ → ℕ → Block
  | 0, x => one x
  | e+1, x =>
    let n := 2^e
    let a := limited (evaluate e) n x
    join a (limited (evaluate e) n a.last)

private theorem valid_evaluate (e x : ℕ) : Valid (2^e) x (evaluate e x) := by
  induction e generalizing x with
  | zero => exact valid_one x
  | succ e ih =>
    rw [pow_succ, Nat.mul_two]
    exact valid_join (valid_limited ih x) (valid_limited ih _)

/-- The equivalence in Proof.lean transfers this directly to the seed-8
    prefix parity inequality. No sample of endpoints replaces a prefix check. -/
theorem safe_of_floor {e x : ℕ} (h : 0 ≤ (evaluate e x).floor) :
    ¬haltedBy (2^e) x := by
  rintro ⟨t,ht,hneg⟩
  exact (not_lt_of_ge (h.trans ((valid_evaluate e x).2.2 t ht))) hneg

theorem credit_of_evaluate (e x : ℕ) :
    credit (2^e) x = (evaluate e x).change := (valid_evaluate e x).2.1

private theorem safe_credit_of_summary {e x : ℕ} {c : ℤ}
    (h : (evaluate e x).floor = 0 ∧ (evaluate e x).change = c) :
    ¬haltedBy (2^e) x ∧ credit (2^e) x = c :=
  ⟨safe_of_floor (by rw [h.1]), (credit_of_evaluate e x).trans h.2⟩

/-- The largest possible loss over m steps occurs exactly on the odd run
    starting from a height congruent to 1 modulo 2^m. -/
theorem full_loss_iff (m y : ℕ) :
    credit m (y+1) = -(m:ℤ) ↔ 2^m ∣ y := by
  induction m generalizing y with
  | zero => simp [credit]
  | succ m ih =>
    have low (x : ℕ) : -(m:ℤ) ≤ credit m x := by
      simpa [credit] using credit_lower 0 m x
    let k := y/2
    rcases Nat.mod_two_eq_zero_or_one y with he | ho
    · have hy : y = 2*k := by dsimp [k]; omega
      have hh : height 1 (y+1) = 3*k+1 := by simp [height]; omega
      have hc : credit 1 (y+1) = -1 := by simp [credit,height,hy]
      have hd : 2^(m+1) ∣ y ↔ 2^m ∣ k := by
        rw [hy,pow_succ,Nat.mul_comm (2^m) 2]
        exact Nat.mul_dvd_mul_iff_left (by decide)
      have hg : Nat.Coprime (2^m) 3 := (by decide : Nat.Coprime 2 3).pow_left m
      rw [hd,show m+1=1+m by omega,(add_steps 1 m (y+1)).2,hc,hh,
          ← hg.dvd_mul_left (m := 3) (n := k), ← ih (3*k)]
      push_cast
      omega
    · have hy : y = 2*k+1 := by dsimp [k]; omega
      have hc : credit 1 (y+1) = 2 := by simp [credit,height,hy,Nat.add_mod]
      have hnd : ¬ 2^(m+1) ∣ y := by
        intro h
        have hp : 2 ∣ 2^(m+1) := by rw [pow_succ]; exact dvd_mul_left _ _
        have h' := hp.trans h
        omega
      rw [iff_false_intro hnd,show m+1=1+m by omega,(add_steps 1 m (y+1)).2,hc]
      have := low (height 1 (y+1))
      push_cast
      exact iff_false_intro (by omega)

/-- At the first possible failure time, the losing lifts of a surviving
    low-bit seed are specified by one linear congruence in the lift index. -/
theorem first_boundary_iff {n x c : ℕ} (safe : ¬haltedBy n x)
    (hc : credit n x = (c:ℤ)) (positive : 1 ≤ height n x) (s : ℕ) :
    haltedBy (n+(c+1)) (x+2^n*s) ↔
      2^(c+1) ∣ (height n x - 1) + 3^n*s := by
  let z := x+2^n*s
  let y := (height n x - 1) + 3^n*s
  have hz : height n z = y+1 := by
    dsimp [z,y]
    rw [(lift n x s).1]
    omega
  have hcz : credit n z = (c:ℤ) := (lift n x s).2.trans hc
  have hs : ¬haltedBy (n+c) z := (exact_horizon safe hc).1 c le_rfl s
  have he : credit (n+(c+1)) z = (c:ℤ)+credit (c+1) (y+1) := by
    rw [(add_steps n (c+1) z).2,hz,hcz]
  change haltedBy (n+(c+1)) z ↔ 2^(c+1) ∣ y
  rw [← full_loss_iff]
  constructor
  · rintro ⟨t,ht,hneg⟩
    have hlast : t = n+(c+1) := by
      by_contra h
      exact hs ⟨t,by omega,hneg⟩
    rw [hlast,he] at hneg
    have lower := credit_lower 0 (c+1) (y+1)
    simp only [show credit 0 (y+1) = 0 by rfl,Nat.zero_add,Int.zero_sub] at lower
    omega
  · intro h
    refine ⟨n+(c+1),le_rfl,?_⟩
    rw [he,h]
    omega

/-- Of the first 2^(c+1) possible extensions, exactly one loses at
    the first time allowed by the known prefix. -/
theorem unique_first_boundary {n x c : ℕ} (safe : ¬haltedBy n x)
    (hc : credit n x = (c:ℤ)) (positive : 1 ≤ height n x) :
    ∃! s : ℕ, s < 2^(c+1) ∧ haltedBy (n+(c+1)) (x+2^n*s) := by
  obtain ⟨s,hs,hs'⟩ := (exact_horizon safe hc).2
  refine ⟨s,⟨hs,hs'⟩,?_⟩
  rintro t ⟨ht,ht'⟩
  have hd := (first_boundary_iff safe hc positive t).mp ht'
  have he := (first_boundary_iff safe hc positive s).mp hs'
  have hg := ((by decide : Nat.Coprime 2 3).pow_left (c+1)).pow_right n
  have hmod := Nat.ModEq.cancel_left_of_coprime hg.gcd_eq_one
    (Nat.ModEq.add_left_cancel' _ (hd.modEq_zero_nat.trans he.modEq_zero_nat.symm))
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hs] using hmod

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The kernel checks the block minimum and final credit together. -/
theorem seed_summary : ¬haltedBy (2^16) 8 ∧ credit (2^16) 8 = 32711 := by
  apply safe_credit_of_summary
  decide +kernel

set_option exponentiation.threshold 65536 in
/-- All low-bit lifts survive 98247 steps. Some such lift first halts
    at the next step, so 98247 is the largest uniform guarantee. -/
theorem uniform_prefix_and_sharpness :
    (∀ s, ¬haltedBy 98247 (8+2^65536*s)) ∧
    ∃ s < 2^32712, ¬haltedBy 98247 (8+2^65536*s) ∧
      haltedBy 98248 (8+2^65536*s) := by
  have safe : ¬haltedBy 65536 8 := seed_summary.1
  have hc : credit 65536 8 = (32711:ℕ) := seed_summary.2
  obtain ⟨hs, hf⟩ := exact_horizon safe hc
  have uniform := hs 32711 le_rfl
  obtain ⟨s, hsize, hhalt⟩ := hf
  exact ⟨uniform, s, hsize, uniform s, hhalt⟩

/-- In particular every actual seed-8 prefix in the certified interval
    meets the required one-third threshold. -/
theorem seed_prefix_bound {n : ℕ} (hn : n ≤ 98247) : n ≤ 3*evens n := by
  have h := uniform_prefix_and_sharpness.1 0
  simp only [Nat.mul_zero,Nat.add_zero] at h
  have hc : 0 ≤ credit n 8 := le_of_not_gt (fun neg => h ⟨n,hn,neg⟩)
  rw [credit_eq_evens] at hc
  omega

/-- Exactly one of the 2^32712 lift indices in the minimal period
    produces a first failure at round 98248. -/
theorem unique_lift_at_98248 :
    ∃! s : ℕ, s < 2^32712 ∧ haltedBy 98248 (8+2^65536*s) := by
  have positive (n : ℕ) : 1 ≤ height n 8 := by
    induction n with
    | zero => decide
    | succ n ih => rw [height]; omega
  have hc : credit 65536 8 = (32711:ℕ) := seed_summary.2
  exact unique_first_boundary seed_summary.1 hc (positive 65536)

#print axioms first_boundary_iff
#print axioms unique_lift_at_98248
#print axioms seed_summary
#print axioms uniform_prefix_and_sharpness
#print axioms seed_prefix_bound

end Antihydra.PrefixCertificate
