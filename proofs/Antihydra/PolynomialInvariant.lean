import proofs.Antihydra.PrefixCertificate
import Mathlib.Tactic.Linarith

namespace Antihydra.PolynomialInvariant

/-- An inductive certificate must keep the machine enabled at every member. -/
structure Safe (I : ℕ → ℕ → Prop) : Prop where
  seed : I 8 0
  even : ∀ {x c}, I x c → x % 2 = 0 → I (3*x/2) (c+2)
  odd : ∀ {x c}, I x c → x % 2 = 1 → 0 < c ∧ I (3*x/2) (c-1)

private theorem reachable {I : ℕ → ℕ → Prop} (inv : Safe I) {x c : ℕ}
    (hx : I x c) (n : ℕ) : ∃ d : ℕ,
      (d:ℤ) = (c:ℤ)+credit n x ∧ I (height n x) d := by
  induction n with
  | zero => exact ⟨c,by simp [credit],hx⟩
  | succ n ih =>
    obtain ⟨d,hd,hi⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one (height n x) with he | ho
    · exact ⟨d+2,by simp [credit,he]; omega,inv.even hi he⟩
    · obtain ⟨pos, hn⟩ := inv.odd hi ho
      exact ⟨d-1,by simp [credit,ho]; omega,hn⟩

private theorem upper_credit (n x : ℕ) : credit n x ≤ 2*(n:ℤ) := by
  induction n with
  | zero => simp [credit]
  | succ n ih =>
    rw [credit, Nat.cast_succ]
    split <;> omega

private theorem exponential_height (n : ℕ) : 8*2^n ≤ height (2*n) 8 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,height,height,pow_succ]
    have hn : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
    omega

private theorem square_le_pow (n : ℕ) : (n+4)^2 ≤ 2^(n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4=(n+4)+1 by omega,pow_succ 2 (n+4)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    nlinarith only [Nat.zero_le (n*n), Nat.zero_le n]

private theorem power_domination (K D : ℕ) : ∃ n, K*(4*n+1)^D ≤ 2^n := by
  let L := 2*(K+D)+4
  let n := 2^L
  have hl : L^2 ≤ 2^L := square_le_pow (2*(K+D))
  have he : K+(L+3)*D ≤ L^2 := by dsimp [L]; nlinarith
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hb : 4*n+1 ≤ 2^(L+3) := by rw [pow_add]; change 4*n+1 ≤ n*8; omega
  refine ⟨n,?_⟩
  calc
    K*(4*n+1)^D ≤ 2^K*(2^(L+3))^D :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hb _)
    _ = 2^(K+(L+3)*D) := by rw [pow_add 2 K, pow_mul]
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (he.trans hl)

private theorem split_twos (p : ℕ) (hp : 0 < p) :
    ∃ k m : ℕ, p = 2^k*m ∧ m % 2 = 1 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases Nat.mod_two_eq_zero_or_one p with he | ho
    · obtain ⟨k,m,hk,hm⟩ := ih (p/2) (by omega) (by omega)
      refine ⟨k+1,m,?_,hm⟩
      calc p = 2*(p/2) := by omega
           _ = 2^(k+1)*m := by rw [hk,pow_succ]; ring
    · exact ⟨0,p,by simp,ho⟩

private theorem tune (a g L : ℕ) (odd : g % 2 = 1) :
    ∃ t, 2^L ∣ a+g*t := by
  induction L with
  | zero => exact ⟨0,by simp⟩
  | succ L ih =>
    obtain ⟨t,k,ht⟩ := ih
    let b := k%2
    have even : 2 ∣ k+g*b := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [b,h] <;> omega
    obtain ⟨q,hq⟩ := even
    refine ⟨t+2^L*b,q,?_⟩
    calc
      a+g*(t+2^L*b) = a+g*t+2^L*(g*b) := by ring
      _ = 2^L*(k+g*b) := by rw [ht]; ring
      _ = 2^(L+1)*q := by rw [hq,pow_succ]; ring

/-- Every horizontal arithmetic progression of positive starting heights
    contains an unsafe state at any fixed initial credit. -/
theorem no_progression {I : ℕ → ℕ → Prop} (inv : Safe I) (x c p : ℕ)
    (hx : 1 ≤ x) (hp : 0 < p) : ∃ t, ¬ I (x+p*t) c := by
  obtain ⟨k,m,rfl,hm⟩ := split_twos p hp
  let L := c+2*k+1
  have hg : (3^k*m)%2=1 := by simp [Nat.mul_mod, Nat.pow_mod,hm]
  obtain ⟨t,ht⟩ := tune (height k x - 1) (3^k*m) L hg
  refine ⟨t,?_⟩
  intro hi
  let z := x+2^k*m*t
  change I z c at hi
  obtain ⟨d,hd,hir⟩ := reachable inv hi k
  have hu := upper_credit k z
  have pos (n : ℕ) : 1 ≤ height n x := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [height]; omega
  have hz : height k z = ((height k x - 1) + (3^k*m)*t)+1 := by
    dsimp [z]
    rw [Nat.mul_assoc (2^k), (lift k x (m*t)).1, ← Nat.mul_assoc (3^k)]
    have := pos k
    omega
  obtain ⟨f,hf,_⟩ := reachable inv hir L
  rw [hz,(PrefixCertificate.full_loss_iff _ _).2 ht] at hf
  dsimp [L] at hf
  omega

/-- If a row repeats above any proposed cutoff, all its members must lie
    below or at that cutoff. This uses only forward closure under its period. -/
theorem row_members_below {I : ℕ → ℕ → Prop} (inv : Safe I)
    {F : ℕ → ℕ} (stable : ∀ c : ℕ, ∃ p > 0, ∀ x, F c < x → ∀ t, I x c → I (x+p*t) c)
    {x c : ℕ} (hi : I x c) : x ≤ F c := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨p,hp,hrow⟩ := stable c
  obtain ⟨t,ht⟩ := no_progression inv x c p (by omega) hp
  exact ht (hrow x h t hi)

/-- An unrestricted cutoff for eventually periodic rows must reach at
    least 8 * 2^n at some credit at most 4n, for every n. -/
theorem cutoff_growth {I : ℕ → ℕ → Prop} (inv : Safe I) {F : ℕ → ℕ}
    (stable : ∀ c : ℕ, ∃ p > 0, ∀ x, F c < x → ∀ t, I x c → I (x+p*t) c) (n : ℕ) :
    ∃ c ≤ 4*n, 8*2^n ≤ F c := by
  obtain ⟨c,hc,hi⟩ := reachable inv inv.seed (2*n)
  have hu := upper_credit (2*n) 8
  exact ⟨c,by push_cast at hc hu; omega,(exponential_height n).trans (row_members_below inv stable hi)⟩

/-- Above a polynomial cutoff, even a credit-dependent positive horizontal
    period is incompatible with inductive safety. -/
theorem no_polynomial_periodic_rows {I : ℕ → ℕ → Prop} (inv : Safe I) (K D : ℕ) :
    ¬ (∀ c : ℕ, ∃ p > 0, ∀ x, K*(c+1)^D < x → ∀ t, I x c → I (x+p*t) c) := by
  intro stable
  obtain ⟨n,hn⟩ := power_domination K D
  obtain ⟨c,hc,hf⟩ := cutoff_growth inv (F := fun c => K*(c+1)^D) stable n
  have hbound : K*(c+1)^D ≤ 2^n := (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.succ_le_succ hc) D)).trans hn
  have hn' : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  change 8*2^n ≤ K*(c+1)^D at hf
  omega

/-- Row periods and cutoffs may depend arbitrarily on the credit. -/
def PeriodicRows (I : ℕ → ℕ → Prop) : Prop :=
  ∃ F : ℕ → ℕ, ∀ c : ℕ, ∃ p > 0, ∀ x, F c < x → ∀ t, I x c ↔ I (x+p*t) c

private theorem height_mono : Monotone (fun n => height n 8) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [height]
  omega

private theorem interval_max (F : ℕ → ℕ) (C : ℕ) : ∃ B, ∀ c ≤ C, F c ≤ B := by
  induction C with
  | zero => exact ⟨F 0,by intro c hc; simp [Nat.eq_zero_of_le_zero hc]⟩
  | succ C ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max B (F (C+1)),?_⟩
    intro c hc
    rcases Nat.lt_or_eq_of_le hc with h | rfl
    · exact (hB c (by omega)).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Without any bound on the cutoff, such an invariant exists exactly when
    the seed survives and its credit tends to positive infinity. -/
theorem periodic_rows_iff_escape :
    (∃ I, Safe I ∧ PeriodicRows I) ↔
    (∀ n, 0 ≤ credit n 8) ∧ (∀ C : ℕ, ∃ N, ∀ n ≥ N, (C:ℤ) < credit n 8) := by
  constructor
  · rintro ⟨I,hi,F,hF⟩
    have stable (c : ℕ) : ∃ p > 0, ∀ x, F c < x → ∀ t, I x c → I (x+p*t) c := by
      obtain ⟨p,hp,hr⟩ := hF c
      exact ⟨p,hp,fun x hx t => (hr x hx t).mp⟩
    constructor
    · intro n
      obtain ⟨d,hd,_⟩ := reachable hi hi.seed n
      omega
    · intro C
      obtain ⟨B,hB⟩ := interval_max F C
      refine ⟨2*B,?_⟩
      intro n hn
      obtain ⟨c,hc,hI⟩ := reachable hi hi.seed n
      have hlow : 8*2^B ≤ height n 8 := (exponential_height B).trans (height_mono hn)
      have high := row_members_below hi stable hI
      have hpow : B < 2^B := Nat.lt_two_pow_self
      by_contra h
      have := hB c (by omega)
      omega
  · rintro ⟨safe,esc⟩
    let I : ℕ → ℕ → Prop := fun x c => ∃ n, x=height n 8 ∧ (c:ℤ)=credit n 8
    refine ⟨I,?_,?_⟩
    · constructor
      · exact ⟨0,rfl,rfl⟩
      · rintro x c ⟨n,rfl,hc⟩ he
        exact ⟨n+1,rfl,by rw [credit,if_pos he]; omega⟩
      · rintro x c ⟨n,rfl,hc⟩ ho
        have h := safe (n+1)
        rw [credit,if_neg (by omega)] at h
        exact ⟨by omega, n+1,rfl,by rw [credit,if_neg (by omega)]; omega⟩
    · choose N hN using esc
      refine ⟨fun c => height (N c) 8,?_⟩
      intro c
      have empty (x : ℕ) (hx : height (N c) 8 < x) : ¬ I x c := by
        rintro ⟨n,rfl,hc⟩
        by_cases hn : n ≤ N c
        · exact (not_lt_of_ge (height_mono hn)) hx
        · have := hN c n (by omega)
          omega
      refine ⟨1,by decide,?_⟩
      intro x hx t
      change height (N c) 8 < x at hx
      exact iff_of_false (empty x hx) (empty _ (by omega))

/-- Integer coefficient list in increasing degree. -/
def poly (z : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::q => a+z*poly z q

private def mass (q : List ℤ) : ℕ := (q.map Int.natAbs).sum

private theorem poly_bound (c : ℕ) (q : List ℤ) :
    (poly c q).natAbs ≤ mass q*(c+1)^q.length := by
  induction q with
  | nil => simp [poly,mass]
  | cons a q ih =>
    have h := Int.natAbs_add_le a ((c:ℤ)*poly c q)
    rw [Int.natAbs_mul] at h
    have hp : 1 ≤ (c+1)^q.length := Nat.one_le_pow _ _ (by omega)
    have ha := Nat.mul_le_mul_left a.natAbs hp
    have hm := Nat.mul_le_mul_left c ih
    simp only [poly,List.length_cons,pow_succ]
    change (a+(c:ℤ)*poly c q).natAbs ≤ (a.natAbs+mass q)*((c+1)^q.length*(c+1))
    have hx : (c:ℤ).natAbs = c := rfl
    rw [hx] at h
    nlinarith only [h,hm,ha,Nat.zero_le (a.natAbs*(c+1)^q.length*c),
      Nat.zero_le (mass q*(c+1)^q.length)]

private theorem bound_le {K L D E : ℕ} (hK : K ≤ L) (hD : D ≤ E) (c : ℕ) :
    K*(c+1)^D ≤ L*(c+1)^E :=
  Nat.mul_le_mul hK (Nat.pow_le_pow_right (by omega) hD)

private theorem coefficient_bound (p : List (List ℤ)) : ∃ K D : ℕ,
    ∀ (c : ℕ) q, q ∈ p → (poly c q).natAbs ≤ K*(c+1)^D := by
  induction p with
  | nil => exact ⟨0,0,by simp⟩
  | cons q p ih =>
    obtain ⟨k,d,ih⟩ := ih
    refine ⟨max (mass q) k,max q.length d,?_⟩
    intro c r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (poly_bound c r).trans (bound_le (le_max_left _ _) (le_max_left _ _) c)
    · exact (ih c r hr).trans (bound_le (le_max_right _ _) (le_max_right _ _) c)

private def SameSign (a b : ℤ) : Prop :=
  (a=0 ∧ b=0) ∨ (0<a ∧ 0<b) ∨ (a<0 ∧ b<0)

private theorem poly_sign (q : List ℤ) (A x z : ℕ)
    (h : ∀ a ∈ q, a.natAbs ≤ A) (hx : A < x) (hz : A < z) :
    SameSign (poly x q) (poly z q) := by
  induction q with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons a q ih =>
    have ha := h a (by simp)
    have au : a ≤ (A:ℤ) := (Int.le_natAbs).trans (by exact_mod_cast ha)
    have al : -(A:ℤ) ≤ a := (by omega : -(A:ℤ) ≤ -(a.natAbs:ℤ)).trans
      (by omega : -(a.natAbs:ℤ) ≤ a)
    have hx' : (A:ℤ) < x := by exact_mod_cast hx
    have hz' : (A:ℤ) < z := by exact_mod_cast hz
    rcases ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) with h0 | hp | hn
    · simp only [poly,h0.1,h0.2,mul_zero,add_zero]
      rcases lt_trichotomy a 0 with h | h | h
      · exact Or.inr (Or.inr ⟨h,h⟩)
      · exact Or.inl ⟨h,h⟩
      · exact Or.inr (Or.inl ⟨h,h⟩)
    · apply Or.inr; apply Or.inl
      have f (u : ℕ) (hu : (A:ℤ) < u) (t : ℤ) (ht : 0<t) : 0<a+(u:ℤ)*t := by
        have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (Int.natCast_nonneg u)
        omega
      exact ⟨f x hx' _ hp.1, f z hz' _ hp.2⟩
    · apply Or.inr; apply Or.inr
      have f (u : ℕ) (hu : (A:ℤ) < u) (t : ℤ) (ht : t<0) : a+(u:ℤ)*t<0 := by
        have hm := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (Int.natCast_nonneg u)
        omega
      exact ⟨f x hx' _ hn.1, f z hz' _ hn.2⟩

/-- Boolean combinations of integer polynomial sign tests and arbitrary
    periodic tests on the height. A period may depend on the credit. -/
inductive Formula where
  | nonnegative (coefficients : List (List ℤ))
  | periodic (test : ℕ → ℕ → Prop)
      (certificate : ∀ c : ℕ, ∃ p > 0, ∀ x t, test x c ↔ test (x+p*t) c)
  | conjunction (left right : Formula)
  | negation (arg : Formula)

def Formula.holds : Formula → ℕ → ℕ → Prop
  | .nonnegative p, x, c => 0 ≤ poly x (p.map (poly c))
  | .periodic test _, x, c => test x c
  | .conjunction f g, x, c => f.holds x c ∧ g.holds x c
  | .negation f, x, c => ¬f.holds x c

private theorem formula_cutoff (f : Formula) : ∃ K D : ℕ, ∀ c : ℕ, ∃ p > 0,
    ∀ x, K*(c+1)^D < x → ∀ t, f.holds x c ↔ f.holds (x+p*t) c := by
  induction f with
  | nonnegative p =>
    obtain ⟨K,D,h⟩ := coefficient_bound p
    refine ⟨K,D,fun c => ⟨1,by decide,?_⟩⟩
    intro x hx t
    have hall : ∀ a ∈ p.map (poly c), a.natAbs ≤ K*(c+1)^D := by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      exact h c q hq
    have hs := poly_sign _ _ x (x+1*t) hall hx (by omega)
    change (0 ≤ poly x _) ↔ (0 ≤ poly (x+1*t : ℕ) _)
    rcases hs with h0 | hp | hn <;> omega
  | periodic test h =>
    refine ⟨0,0,?_⟩
    intro c
    obtain ⟨p,hp,ht⟩ := h c
    exact ⟨p,hp,fun x _ t => ht x t⟩
  | conjunction f g hf hg =>
    obtain ⟨K,D,hf⟩ := hf
    obtain ⟨L,E,hg⟩ := hg
    refine ⟨max K L,max D E,?_⟩
    intro c
    obtain ⟨p,hp,hp'⟩ := hf c
    obtain ⟨q,hq,hq'⟩ := hg c
    refine ⟨p*q,Nat.mul_pos hp hq,?_⟩
    intro x hx t
    have h1 := hp' x ((bound_le (le_max_left _ _) (le_max_left _ _) c).trans_lt hx) (q*t)
    have h2 := hq' x ((bound_le (le_max_right _ _) (le_max_right _ _) c).trans_lt hx) (p*t)
    simpa only [Formula.holds,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      using and_congr h1 h2
  | negation f hf =>
    obtain ⟨K,D,hf⟩ := hf
    refine ⟨K,D,?_⟩
    intro c
    obtain ⟨p,hp,hs⟩ := hf c
    exact ⟨p,hp,fun x hx t => not_congr (hs x hx t)⟩

/-- No finite Boolean combination of the allowed polynomial comparisons
    and periodic row predicates certifies safety from the blank-tape seed. -/
theorem no_polynomial_periodic_invariant (f : Formula) : ¬ Safe f.holds := by
  intro inv
  obtain ⟨K,D,h⟩ := formula_cutoff f
  apply no_polynomial_periodic_rows inv K D
  intro c
  obtain ⟨p,hp,hs⟩ := h c
  exact ⟨p,hp,fun x hx t => (hs x hx t).mp⟩

#print axioms periodic_rows_iff_escape
#print axioms cutoff_growth
#print axioms no_progression
#print axioms no_polynomial_periodic_rows
#print axioms no_polynomial_periodic_invariant

end Antihydra.PolynomialInvariant
