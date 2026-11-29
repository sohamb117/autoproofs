import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.GCD.Basic

namespace Antihydra

set_option maxRecDepth 8192

/-- Heights and credit are extended past halting to simplify first-halt statements. -/
def height : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => 3 * height n x / 2

def credit : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, x => credit n x + (if height n x % 2 = 0 then 2 else -1)

def haltedBy (n x : ℕ) : Prop := ∃ t ≤ n, credit t x < 0

def evens : ℕ → ℕ
  | 0 => 0
  | n+1 => evens n + if height n 8 % 2 = 0 then 1 else 0

private theorem height_floor (s : ℕ) :
    8 ≤ height s 8 ∧ 2^s * height s 8 ≤ 3^s * 8 := by
  induction s with
  | zero => simp [height]
  | succ s ih =>
    have ha : 2 * (3*height s 8 /2) ≤ 3*height s 8 := by omega
    constructor
    · change 8 ≤ 3*height s 8 / 2; omega
    · calc 2^(s+1)*height (s+1) 8 = 2^s*(2*(3*height s 8 / 2)) := by rw [pow_succ,height]; ring
           _ ≤ 2^s*(3*height s 8) := Nat.mul_le_mul_left _ ha
           _ = 3*(2^s*height s 8) := by ring
           _ ≤ 3*(3^s*8) := Nat.mul_le_mul_left _ ih.2
           _ = 3^(s+1)*8 := by ring

theorem credit_eq_evens (n : ℕ) : credit n 8 = 3*(evens n:ℤ) - (n:ℤ) := by
  induction n with
  | zero => simp [credit, evens]
  | succ n ih =>
    rw [credit,evens,ih]
    by_cases h : height n 8 % 2 = 0 <;> simp [h] <;> omega

theorem seed8_safe_iff_density : (∀ n, ¬haltedBy n 8) ↔ ∀ n, n ≤ 3*evens n := by
  constructor
  · intro h n
    have hneg : ¬ (credit n 8 < 0) := fun neg => h n ⟨n, le_rfl, neg⟩
    rw [credit_eq_evens] at hneg
    omega
  · rintro h n ⟨t, _, hneg⟩
    have := h t
    rw [credit_eq_evens] at hneg
    omega

/-! ## Exact rational-base certificate at the seed `7 = 8 - 1`

Digits are stored least significant first: the head of the list is the last
round performed. A `true` digit records an even height. The shift by one turns
the orbit into the bottom branch of the number 7 in the base-3/2 tree.
The canonical most-significant-first representation of 7 is `2122`.
-/

def bits : ℕ → List Bool
  | 0 => []
  | n+1 => (height n 8 % 2 == 0)::bits n

/-- Numerator after appending the supplied digits to the rational-base state 7.
    Its denominator is `2^w.length`. -/
def numerator : List Bool → ℕ
  | [] => 7
  | b::w => 3*numerator w+2^w.length*b.toNat

@[simp] theorem bits_length (n : ℕ) : (bits n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits,ih]

private theorem shift_step (n : ℕ) :
    2*(height (n+1) 8-1) = 3*(height n 8-1)+(height n 8%2==0).toNat := by
  have hh := (height_floor n).1
  change 2*(3*height n 8/2-1) = _
  by_cases h : height n 8 % 2 = 0
  · rw [show (height n 8%2==0).toNat = 1 by simp [h]]
    omega
  · rw [show (height n 8%2==0).toNat = 0 by simp [h]]
    omega

theorem numerator_bits (n : ℕ) : numerator (bits n) = 2^n*(height n 8-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [bits, numerator, bits_length, ih]
    calc 3 * (2 ^ n * (height n 8 - 1)) + 2 ^ n * (height n 8 % 2 == 0).toNat
         = 2^n*(3*(height n 8-1)+(height n 8%2==0).toNat) := by ring
      _ = 2^(n+1)*(height (n+1) 8-1) := by rw [← shift_step]; ring

/-- Integrality at the endpoint already forces all digits, with no tests on
    the intermediate rational-base numerals. -/
theorem valid_iff_seed_word (w : List Bool) :
    2^w.length ∣ numerator w ↔ w=bits w.length := by
  induction w with
  | nil => simp [numerator,bits]
  | cons b w ih =>
    constructor
    · rintro ⟨j,hj⟩
      simp only [List.length_cons, numerator, pow_succ] at hj
      have dvd : 2^w.length ∣ 3*numerator w := by
        apply (Nat.dvd_add_left (dvd_mul_right _ b.toNat)).mp
        exact ⟨2*j,by rw [hj]; ring⟩
      have cop : Nat.Coprime (2^w.length) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
      have hw := ih.mp (cop.dvd_of_dvd_mul_left dvd)
      have hnum : numerator w = 2^w.length*(height w.length 8-1) := by
        calc numerator w = numerator (bits w.length) := congrArg numerator hw
             _ = _ := numerator_bits _
      rw [hnum] at hj
      have eq : 2^w.length*(3*(height w.length 8-1)+b.toNat) = 2^w.length*(2*j) := by
        calc _ = 3*(2^w.length*(height w.length 8-1))+2^w.length*b.toNat := by ring
             _ = 2^w.length*2*j := hj
             _ = _ := by ring
      have hsmall := Nat.eq_of_mul_eq_mul_left (show 0<2^w.length by positivity) eq
      have hh := (height_floor w.length).1
      have hb : b = (height w.length 8%2==0) := by
        cases b <;> simp at hsmall ⊢ <;> omega
      simp only [List.length_cons,bits,List.cons.injEq]
      exact ⟨hb,hw⟩
    · intro h
      have : numerator (b::w) = numerator (bits (b::w).length) := congrArg numerator h
      rw [this,numerator_bits]
      exact dvd_mul_right _ _

private theorem bits_count (n : ℕ) : (bits n).count true = evens n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : height n 8 % 2 = 0 <;> simp [evens,bits,ih,h]

private theorem drop_bits (n k : ℕ) (hk : k ≤ n) : (bits n).drop k = bits (n-k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [bits,ih n (by omega)]

/-- Preorder encodings of complete ternary trees, stored reversed: a `true`
    replaces one open slot by three, and a `false` consumes one slot. -/
def treeCode (w : List Bool) : Prop :=
  3*w.count true+1 = w.length ∧ ∀ t < w.length, t ≤ 3*(w.drop (w.length-t)).count true

/-- Exact counterexample criterion: a full ternary tree with integral numerator
    at the rational-base root `7`. -/
theorem halts_iff_divisible_tree : (∃ n, haltedBy n 8) ↔
    ∃ w : List Bool, treeCode w ∧ 2^w.length ∣ numerator w := by
  constructor
  · rintro ⟨_,t,_,neg⟩
    rw [credit_eq_evens] at neg
    have ex : ∃ j, 3*evens j < j := ⟨t,by omega⟩
    let n := Nat.find ex
    have bad : 3*evens n < n := Nat.find_spec ex
    have pre (j : ℕ) (h : j<n) : j≤3*evens j := by
      have := Nat.find_min ex h; omega
    have first : 3*evens n+1=n := by
      cases hn : n with
      | zero => omega
      | succ p =>
        have hp := pre p (by omega)
        have hmono : evens p ≤ evens n := by rw [hn,evens]; omega
        rw [← hn]
        omega
    refine ⟨bits n, ⟨by simpa only [bits_count,bits_length] using first, ?_⟩, ?_⟩
    · simp only [bits_length]
      intro t ht
      rw [drop_bits _ _ (by omega), show n-(n-t)=t by omega,bits_count]
      exact pre _ ht
    · apply (valid_iff_seed_word _).mpr
      simp
  · rintro ⟨w, ⟨hfin, _⟩, hd⟩
    have hw := (valid_iff_seed_word w).mp hd
    have cnt : w.count true = evens w.length := by
      calc w.count true = (bits w.length).count true := congrArg (List.count true) hw
           _ = _ := bits_count _
    rw [cnt] at hfin
    refine ⟨w.length, w.length,le_rfl, ?_⟩
    rw [credit_eq_evens]; omega

#print axioms valid_iff_seed_word
#print axioms halts_iff_divisible_tree

/-! ## Bounds on blocks of odd rounds -/

theorem odd_block_scale (s r : ℕ) (odd : ∀ j < r, height (s+j) 8 % 2 = 1) :
    2^r * (height (s+r) 8-1) = 3^r * (height s 8-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (fun j h => odd j (by omega))
    have hpar := odd r (by omega)
    have hp := (height_floor (s+r)).1
    have hf : 2*(height (s+r+1) 8-1) = 3*(height (s+r) 8-1) := by rw [height]; omega
    calc 2^(r+1)*(height (s+(r+1)) 8-1) = 2^r*(2*(height (s+r+1) 8-1)) := by rw [pow_succ]; ring
         _ = 2^r*(3*(height (s+r) 8-1)) := by rw [hf]
         _ = 3*(2^r*(height (s+r) 8-1)) := by ring
         _ = 3^(r+1)*(height s 8-1) := by rw [prev]; ring

theorem odd_run_bound (s r : ℕ) (odd : ∀ j < r, height (s+j) 8 % 2 = 1) :
    5*r < 3*s+15 := by
  have eq := odd_block_scale s r odd
  have cop : Nat.Coprime (2^r) (3^r) := ((show Nat.Coprime 2 3 by decide).pow_left r).pow_right r
  have hd : 2^r ∣ height s 8-1 := cop.dvd_of_dvd_mul_left ⟨_, eq.symm⟩
  obtain ⟨lo, hi⟩ := height_floor s
  have hle := Nat.le_of_dvd (show 0 < height s 8-1 by omega) hd
  have e : (2:ℕ)^(s+r) < 3^s*8 := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_left (show 2^r < height s 8 by omega) (by positivity)).trans_le hi
  have ep := Nat.pow_lt_pow_left e (show 5≠0 by decide)
  have e3 : (3:ℕ)^(s*5) ≤ 2^(s*8) := by
    rw [Nat.mul_comm s 5, Nat.mul_comm s 8, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) s
  have big : (2:ℕ)^((s+r)*5) < 2^(s*8+15) := by
    calc 2^((s+r)*5) < (3^s*8)^5 := by simpa only [pow_mul] using ep
         _ = 3^(s*5)*8^5 := by rw [mul_pow, pow_mul]
         _ ≤ 2^(s*8)*8^5 := Nat.mul_le_mul_right _ e3
         _ = 2^(s*8+15) := by rw [pow_add]; norm_num
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp big
  omega

private theorem last_even (n : ℕ) : n=0 ∨ ∃ p r : ℕ,
    n=p+1+r ∧ evens n=evens p+1 ∧ ∀ j<r, height (p+1+j) 8 % 2 = 1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    right
    by_cases h : height n 8 % 2 = 0
    · exact ⟨n, 0, by omega, by simp [evens,h], by simp⟩
    · rcases ih with rfl | ⟨p,r,ht,he,ho⟩
      · exact False.elim (h (by decide))
      · refine ⟨p,r+1, by omega, by simp [evens,h,he], ?_⟩
        intro j hj
        by_cases hl : j < r
        · exact ho j hl
        · rw [show j=r by omega, ← ht]; omega

theorem evens_growth (n : ℕ) : 5^(evens n)*(n+8) ≤ 8^(evens n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | ⟨p,r,ht,he,ho⟩ := last_even n
    · decide
    · have hr := odd_run_bound (p+1) r ho
      have prev := ih p (by omega)
      have shrink : 5*(n+8) ≤ 8*(p+8) := by omega
      calc 5^evens n*(n+8) = 5^evens p*(5*(n+8)) := by rw [he,pow_succ]; ring
           _ ≤ 5^evens p*(8*(p+8)) := Nat.mul_le_mul_left _ shrink
           _ = 8*(5^evens p*(p+8)) := by ring
           _ ≤ 8*8^(evens p+1) := Nat.mul_le_mul_left _ prev
           _ = 8^(evens n+1) := by rw [he]; ring

/-! ## Low-bit extensions -/

theorem lift (n x s : ℕ) :
    height n (x + 2^n*s) = height n x + 3^n*s ∧
    credit n (x + 2^n*s) = credit n x := by
  induction n generalizing s with
  | zero => simp [height, credit]
  | succ n ih =>
    have ih' := ih (2*s)
    rw [show (2:ℕ)^(n+1)*s = 2^n*(2*s) by ring]
    simp only [height, credit, ih'.1, ih'.2]
    have he : 3^n*(2*s) = 2*(3^n*s) := by ring
    rw [he]
    constructor
    · rw [show 3*(height n x + 2*(3^n*s)) = 3*height n x + 2*(3^(n+1)*s) by ring]
      omega
    · simp

private theorem append_parity (n x p : ℕ) (hp : p < 2) :
    ∃ e ≤ 1, height n (x + 2^n*e) % 2 = p := by
  have hodd : (3:ℕ)^n % 2 = 1 := by simp [Nat.pow_mod]
  by_cases h : height n x % 2 = p
  · exact ⟨0, by decide, by simpa using h⟩
  · refine ⟨1, le_rfl, ?_⟩
    rw [(lift n x 1).1, Nat.mul_one]
    omega

theorem credit_lower (n k x : ℕ) : credit n x - (k:ℤ) ≤ credit (n+k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.add_succ, credit, Nat.cast_succ]
    change credit n x - (↑k + 1) ≤ credit (n+k) x + (if height (n+k) x % 2 = 0 then 2 else -1)
    split <;> omega

theorem worst_extension (n k x : ℕ) : ∃ s < 2^k,
    credit (n+k) (x + 2^n*s) = credit n x - (k:ℤ) := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hb⟩ := ih
    let y := x + 2^n*s
    obtain ⟨e, he, hp⟩ := append_parity (n+k) y 1 (by decide)
    refine ⟨s+2^k*e, ?_, ?_⟩
    · have := Nat.mul_le_mul_left (2^k) he
      rw [pow_succ]
      omega
    · have hxy : x+2^n*(s+2^k*e) = y+2^(n+k)*e := by dsimp [y]; rw [pow_add]; ring
      rw [hxy, Nat.add_succ, credit, hp, (lift (n+k) y e).2]
      change credit (n+k) (x+2^n*s) + _ = _
      rw [hb]
      simp
      omega

private theorem agree {t n : ℕ} (h : t ≤ n) (x s : ℕ) :
    credit t (x + 2^n*s) = credit t x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_assoc, (lift t x (2^d*s)).2]

theorem exact_horizon {n x c : ℕ} (safe : ¬haltedBy n x) (hc : credit n x = (c:ℤ)) :
    (∀ k ≤ c, ∀ s, ¬haltedBy (n+k) (x+2^n*s)) ∧
    ∃ s < 2^(c+1), haltedBy (n+(c+1)) (x+2^n*s) := by
  constructor
  · intro k hk s ⟨t, ht, hneg⟩
    by_cases h : t ≤ n
    · rw [agree h x s] at hneg
      exact safe ⟨t, h, hneg⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ t by omega)
      have hlow := credit_lower n d (x+2^n*s)
      rw [(lift n x s).2, hc] at hlow
      omega
  · obtain ⟨s, hs, hb⟩ := worst_extension n (c+1) x
    refine ⟨s, hs, n+(c+1), le_rfl, ?_⟩
    rw [hb, hc]
    omega

private def survived : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, x => survived t x && decide (0 ≤ credit (t+1) x)

private theorem safe_of_survived {n x : ℕ} (h : survived n x = true) : ¬haltedBy n x := by
  induction n with
  | zero => rintro ⟨t, ht, hneg⟩; simp [Nat.eq_zero_of_le_zero ht, credit] at hneg
  | succ n ih =>
    simp only [survived, Bool.and_eq_true, decide_eq_true_eq] at h
    rintro ⟨t, ht, hneg⟩
    rcases Nat.lt_or_eq_of_le ht with lt | rfl
    · exact ih h.1 ⟨t, by omega, hneg⟩
    · omega

theorem seed64_safe (s : ℕ) : ¬haltedBy 99 (8+2^64*s) := by
  exact (exact_horizon (n:=64) (x:=8) (c:=35) (safe_of_survived (by decide)) (by decide)).1 35 le_rfl s

theorem seed64_witness : ∃ s < 2^36, 8+2^64*s = 455143364902819875766314991624 ∧
    haltedBy 100 (8+2^64*s) := by
  refine ⟨24673371251, by decide, by decide, 100, le_rfl, ?_⟩
  decide

def scan {Q : Type} (step : Q → Bool → Q) : ℕ → Q → ℕ → Q
  | 0, q, _ => q
  | n+1, q, x => scan step n (step q (x % 2 == 1)) (x / 2)

private theorem best_extension {n x c : ℕ} (safe : ¬haltedBy n x) (hc : credit n x = (c:ℤ))
    (k : ℕ) : ∃ s < 2^k, ¬haltedBy (n+k) (x+2^n*s) ∧
    credit (n+k) (x+2^n*s) = ((c+2*k:ℕ):ℤ) := by
  induction k with
  | zero => simpa using (show ∃ s < 1, ¬haltedBy n (x+2^n*s) ∧ credit n (x+2^n*s) = (c:ℤ) from
      ⟨0, by decide, by simpa using safe, by simpa using hc⟩)
  | succ k ih =>
    obtain ⟨s, hs, hy, hc'⟩ := ih
    let y := x+2^n*s
    obtain ⟨e, he, hp⟩ := append_parity (n+k) y 0 (by decide)
    refine ⟨s+2^k*e, ?_, ?_⟩
    · have := Nat.mul_le_mul_left (2^k) he
      rw [pow_succ]
      omega
    · have hxy : x+2^n*(s+2^k*e) = y+2^(n+k)*e := by dsimp [y]; rw [pow_add]; ring
      rw [hxy, Nat.add_succ]
      have hnext : credit (n+k+1) (y+2^(n+k)*e) = ((c+2*(k+1):ℕ):ℤ) := by
        rw [credit, hp, if_pos rfl, (lift (n+k) y e).2]
        change credit (n+k) (x+2^n*s) + _ = _
        rw [hc']; omega
      refine ⟨?_, hnext⟩
      rintro ⟨t, ht, hneg⟩
      by_cases h : t ≤ n+k
      · rw [agree h y e] at hneg
        exact hy ⟨t,h,hneg⟩
      · rw [show t=n+k+1 by omega, hnext] at hneg
        omega

private theorem read_join {Q : Type} (step : Q → Bool → Q) (q : Q) (n k x s : ℕ)
    (hx : x < 2^n) : scan step (n+k) q (x+2^n*s) = scan step k (scan step n q x) s := by
  induction n generalizing x q with
  | zero => simp at hx; simp [hx, scan]
  | succ n ih =>
    rw [Nat.succ_add, show (2:ℕ)^(n+1)*s = (2^n*s)*2 by ring, scan]
    rw [show (x+2^n*s*2)/2 = x/2 + 2^n*s by omega,
        show (x+2^n*s*2)%2 = x%2 by omega]
    rw [ih _ _ (by rw [pow_succ] at hx; omega)]
    rfl

theorem no_local_recognizer {Q : Type} [Finite Q] (q : Q) (step : Q → Bool → Q)
    (accept : Q → Prop) {w base c : ℕ} (hb : base < 2^w) (safe : ¬haltedBy w base)
    (hc : credit w base = (c:ℤ)) : ¬ (∀ d s,
      accept (scan step (w+d) q (base+2^w*s)) ↔ haltedBy (w+d) (base+2^w*s)) := by
  intro correct
  choose b bound safeB creditB using best_extension safe hc
  let x (n : ℕ) := base+2^w*b n
  have hbound (n : ℕ) : x n < 2^(w+n) := by
    dsimp [x]; rw [pow_add]
    calc base+2^w*b n < 2^w+2^w*b n := Nat.add_lt_add_right hb _
         _ = 2^w*(b n+1) := by ring
         _ ≤ 2^w*2^n := Nat.mul_le_mul_left _ (bound n)
  have cor (n k s : ℕ) : accept (scan step (w+n+k) q (x n+2^(w+n)*s)) ↔
      haltedBy (w+n+k) (x n+2^(w+n)*s) := by
    have h : x n+2^(w+n)*s = base+2^w*(b n+2^n*s) := by dsimp [x]; rw [pow_add]; ring
    rw [Nat.add_assoc, h]
    exact correct _ _
  have different (n m : ℕ) (hlt : n < m) : scan step (w+n) q (x n) ≠ scan step (w+m) q (x m) := by
    intro eqnm
    obtain ⟨s, _, yes⟩ := (exact_horizon (safeB n) (creditB n)).2
    have no := (exact_horizon (safeB m) (creditB m)).1 (c+2*n+1) (by omega) s
    apply no
    apply (cor m _ _).mp
    rw [read_join _ _ _ _ _ _ (hbound m), ← eqnm, ← read_join _ _ _ _ _ _ (hbound n)]
    exact (cor n _ _).mpr yes
  obtain ⟨a,b',hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => scan step (w+n) q (x n))
  rcases lt_or_gt_of_ne hne with h | h
  · exact different _ _ h heq
  · exact different _ _ h heq.symm

theorem seed8_no_recognizer {Q : Type} [Finite Q] (q : Q) (step : Q → Bool → Q)
    (accept : Q → Prop) : ¬ (∀ d s,
      accept (scan step (4+d) q (8+16*s)) ↔ haltedBy (4+d) (8+16*s)) :=
  no_local_recognizer q step accept (w:=4) (base:=8) (c:=5) (by decide)
    (safe_of_survived (by decide)) (by decide)

#print axioms exact_horizon
#print axioms no_local_recognizer
#print axioms seed8_no_recognizer
#print axioms seed64_safe
#print axioms seed64_witness
#print axioms odd_block_scale
#print axioms odd_run_bound
#print axioms evens_growth
#print axioms seed8_safe_iff_density

/-! ## Certificates represented by literal ternary trees -/

inductive TernaryTree where
  | leaf
  | node (left middle right : TernaryTree)

def TernaryTree.preorder : TernaryTree → List Bool
  | .leaf => [false]
  | .node l m r => true :: (l.preorder ++ m.preorder ++ r.preorder)

private inductive Slots : ℕ → List Bool → Prop where
  | nil : Slots 0 []
  | leaf {k w} : Slots k w → Slots (k+1) (false::w)
  | node {k w} : Slots (k+3) w → Slots (k+1) (true::w)

private def prefixBudget (k : ℕ) (w : List Bool) : Prop :=
  w.length = 3*w.count true + k ∧ ∀ t < w.length, t < 3*(w.take t).count true+k

private theorem budget_cons (b : Bool) (k : ℕ) (w : List Bool) :
    prefixBudget (k+1) (b::w) ↔ prefixBudget (k+3*b.toNat) w := by
  constructor
  · rintro ⟨tot,safe⟩
    constructor
    · cases b <;> simp at tot ⊢ <;> omega
    · intro t ht
      have h := safe (t+1) (by simpa using ht)
      cases b <;> simp at h ⊢ <;> omega
  · rintro ⟨tot,safe⟩
    constructor
    · cases b <;> simp at tot ⊢ <;> omega
    · intro t ht
      cases t with
      | zero => simp
      | succ t =>
        have h := safe t (by simpa using ht)
        cases b <;> simp at h ⊢ <;> omega

private theorem slots_iff_budget {k w} : Slots k w ↔ prefixBudget k w := by
  constructor
  · intro h
    induction h with
    | nil => simp [prefixBudget]
    | leaf h ih => apply (budget_cons _ _ _).mpr; simpa using ih
    | node h ih => apply (budget_cons _ _ _).mpr; simpa using ih
  · induction w generalizing k with
    | nil =>
      rintro ⟨h,_⟩
      have hk : k=0 := by simpa [eq_comm] using h
      subst k
      exact .nil
    | cons b w ih =>
      intro h
      cases k with
      | zero => have bad := h.2 0 (by simp); simp at bad
      | succ k =>
        have h' := (budget_cons b k w).mp h
        cases b with
        | false => exact .leaf (ih (by simpa using h'))
        | true => exact .node (ih (by simpa using h'))

private theorem decode_slots {k w} (h : Slots k w) :
    ∃ ts : List TernaryTree, ts.length=k ∧ ts.flatMap TernaryTree.preorder=w := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | leaf h ih =>
    obtain ⟨ts, he, rfl⟩ := ih
    exact ⟨.leaf::ts,by simp [he], by simp [TernaryTree.preorder]⟩
  | @node k w h ih =>
    obtain ⟨ts, he, rfl⟩ := ih
    cases ts with
    | nil => simp at he
    | cons l ts =>
      cases ts with
      | nil => simp at he
      | cons m ts =>
        cases ts with
        | nil => simp at he
        | cons r ts =>
          refine ⟨.node l m r::ts, ?_, ?_⟩
          · simp at he ⊢; omega
          · simp [TernaryTree.preorder,List.append_assoc]

private theorem encode_slots (t : TernaryTree) {k w} (h : Slots k w) :
    Slots (k+1) (t.preorder++w) := by
  induction t generalizing k w with
  | leaf => simpa [TernaryTree.preorder] using Slots.leaf h
  | node l m r hl hm hr =>
    simpa [TernaryTree.preorder,List.append_assoc] using Slots.node (hl (hm (hr h)))

private theorem treeCode_iff_slots (w : List Bool) : treeCode w ↔ Slots 1 w.reverse := by
  rw [slots_iff_budget]
  simp only [treeCode, prefixBudget,List.length_reverse,List.count_reverse,List.take_reverse]
  constructor
  · rintro ⟨tot,hs⟩; exact ⟨tot.symm, fun i hi => by have := hs i hi; omega⟩
  · rintro ⟨tot,hs⟩; exact ⟨tot.symm, fun i hi => by have := hs i hi; omega⟩

theorem treeCode_iff_preorder (w : List Bool) :
    treeCode w ↔ ∃ t : TernaryTree, t.preorder.reverse = w := by
  rw [treeCode_iff_slots]
  constructor
  · intro h
    obtain ⟨ts,he,hw⟩ := decode_slots h
    cases ts with
    | nil => simp at he
    | cons t ts =>
      have z : ts=[] := by simpa using he
      subst ts
      simp at hw
      exact ⟨t,by simp [hw]⟩
  · rintro ⟨t,rfl⟩
    simpa using encode_slots t Slots.nil

theorem halts_iff_literal_tree : (∃ n, haltedBy n 8) ↔ ∃ t : TernaryTree,
    2^t.preorder.length ∣ numerator t.preorder.reverse := by
  rw [halts_iff_divisible_tree]
  constructor
  · rintro ⟨w,h,hd⟩
    obtain ⟨t,rfl⟩ := (treeCode_iff_preorder _).mp h
    exact ⟨t,by simpa using hd⟩
  · rintro ⟨t,hd⟩
    exact ⟨_, (treeCode_iff_preorder _).mpr ⟨t,rfl⟩,by simpa using hd⟩

#print axioms halts_iff_literal_tree
end Antihydra
