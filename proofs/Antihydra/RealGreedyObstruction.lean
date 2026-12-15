import proofs.Antihydra.MahlerQuarter

namespace Antihydra.RealGreedyObstruction

open MahlerOrbit

/-- Take digit one whenever the scaled real state can pay for it. -/
noncomputable def digit (x : ℝ) : ℕ := if 1≤(3/2:ℝ)*x then 1 else 0

noncomputable def advance (x : ℝ) : ℝ := (3/2:ℝ)*x-digit x

noncomputable def digits : ℕ → ℝ → List ℕ
  | 0, _ => []
  | n+1, x => digit x :: digits n (advance x)

private def agrees : List ℕ → ℚ → ℚ → Bool
  | [], _, _ => true
  | b::bs, lo, hi =>
    (if b=0 then decide ((3/2:ℚ)*hi<1) else decide (b=1 ∧ 1≤(3/2:ℚ)*lo)) &&
      agrees bs ((3/2:ℚ)*lo-b) ((3/2:ℚ)*hi-b)

private theorem interval {w : List ℕ} {lo hi : ℚ} {x : ℝ}
    (cert : agrees w lo hi=true) (low : (lo:ℝ)≤x) (high : x≤(hi:ℝ)) :
    digits w.length x=w := by
  induction w generalizing lo hi x with
  | nil => rfl
  | cons b bs ih =>
    simp only [agrees,Bool.and_eq_true] at cert
    obtain ⟨test,tail⟩ := cert
    have picked : digit x=b := by
      by_cases zero : b=0
      · simp [zero] at test
        have h : (((3/2:ℚ)*hi:ℚ):ℝ)<((1:ℚ):ℝ) := Rat.cast_lt.mpr test
        push_cast at h
        simp [digit,zero,show ¬1≤(3/2:ℝ)*x by linarith]
      · simp only [if_neg zero,decide_eq_true_eq] at test
        have h : ((1:ℚ):ℝ)≤(((3/2:ℚ)*lo:ℚ):ℝ) := Rat.cast_le.mpr test.2
        push_cast at h
        simp [digit,test.1,show 1≤(3/2:ℝ)*x by linarith]
    simp only [List.length_cons,digits,picked,List.cons.injEq,true_and]
    apply ih tail
    · unfold advance
      push_cast
      rw [picked]
      linarith
    · unfold advance
      push_cast
      rw [picked]
      linarith

/-- The first 49 digits selected for this exact real seed. -/
def word : List ℕ := [1,1,1,1,0,1,0,0,1,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,
  0,1,0,0,0,1,0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,0,0]

theorem selected : digits 49 (2*f 0)=word := by
  let lo : ℚ := 1728354524112/10^12
  let hi : ℚ := 1728354524114/10^12
  have check : agrees word lo hi=true := by decide +kernel
  have low : (lo:ℝ)≤2*f 0 := by
    dsimp [lo]; push_cast; linarith [seed_fraction_enclosure.1]
  have high : 2*f 0≤(hi:ℝ) := by
    dsimp [hi]; push_cast; linarith [seed_fraction_enclosure.2]
  exact interval check low high

theorem real_seed_disagreement :
    (3*(((digits 49 (2*f 0)).sum:ℕ):ℤ)-49 : ℤ) = -1 ∧
      evens 49=24 ∧ credit 49 8=23 := by
  rw [selected]
  decide +kernel

private theorem take_digits (n m : ℕ) (x : ℝ) :
    (digits (n+m) x).take n=digits n x := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih => simp [Nat.succ_add,digits,ih]

/-- Round 49 is the first negative credit of this real greedy expansion. -/
theorem before_49 {n : ℕ} (hn : n<49) : n≤3*(digits n (2*f 0)).sum := by
  have checked : ∀ j : Fin 49, j.val≤3*(word.take j.val).sum := by decide +kernel
  have shorter := take_digits n (49-n) (2*f 0)
  rw [show n+(49-n)=49 by omega,selected] at shorter
  rw [←shorter]
  exact checked ⟨n,hn⟩

private theorem bounded_digit (x : ℝ) : digit x≤1 := by
  unfold digit
  split <;> omega

private theorem unit_interval {x : ℝ} (lo : 0≤x) (hi : x<1) :
    0≤advance x ∧ advance x<1 := by
  unfold advance digit
  split <;> rename_i h <;> norm_num <;> constructor <;> linarith

/-- At a greedy state below one, a selected one leaves a state below one half. -/
theorem separated {x : ℝ} (hi : x<1) : digit x+digit (advance x)≤1 := by
  by_cases h : 1≤(3/2:ℝ)*x
  · have one : digit x=1 := if_pos h
    have next : digit (advance x)=0 := by
      apply if_neg
      rw [advance,one]
      push_cast
      linarith
    omega
  · rw [show digit x=0 from if_neg h]
    exact Nat.zero_add _ ▸ bounded_digit _

private theorem half_count (n : ℕ) {x : ℝ} (lo : 0≤x) (hi : x<1) :
    2*(digits n x).sum≤n+digit x := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    have small := unit_interval lo hi
    have prev := ih small.1 small.2
    have adjacent := separated hi
    simp only [digits,List.sum_cons]
    omega

/-- The reflected expansion selects the complement of each greedy digit of
2−x. On this seed it has at least half ones in every prefix. -/
theorem reflected_solvent (n : ℕ) :
    n≤2*(n-(digits n (2*(1-f 0))).sum) := by
  have lower := seed_fraction_enclosure.1
  have upper := seed_fraction_enclosure.2
  have lo : 0≤2*(1-f 0) := by linarith
  have hi : 2*(1-f 0)<1 := by linarith
  have first : digit (2*(1-f 0))=0 := if_neg (by linarith)
  have bound := half_count n lo hi
  rw [first] at bound
  omega

/-- The binary value of a finite word read at radix 3/2. -/
noncomputable def value : List ℕ → ℝ
  | [] => 0
  | b::bs => (2/3:ℝ)*(b+value bs)

/-- Digits of the reflected expansion of x. -/
noncomputable def reflected (n : ℕ) (x : ℝ) : List ℕ :=
  (digits n (2-x)).map (fun b => 1-b)

private noncomputable def remainder : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => remainder n (advance x)

private theorem remainder_bounds (n : ℕ) {x : ℝ} (lo : 0≤x) (hi : x≤2) :
    0≤remainder n x ∧ remainder n x≤2 := by
  induction n generalizing x with
  | zero => exact ⟨lo,hi⟩
  | succ n ih =>
    apply ih
    · unfold advance digit
      split <;> rename_i h <;> norm_num <;> linarith
    · unfold advance digit
      split <;> rename_i h <;> norm_num <;> linarith

private theorem representations (n : ℕ) (x : ℝ) :
    value (digits n x)+(2/3:ℝ)^n*remainder n x=x ∧
    value ((digits n x).map (fun b => 1-b))+(2/3:ℝ)^n*(2-remainder n x)=2-x := by
  induction n generalizing x with
  | zero => simp [value,digits,remainder]
  | succ n ih =>
    obtain ⟨g,r⟩ := ih (advance x)
    simp only [digits,remainder,value,List.map_cons,pow_succ]
    rw [Nat.cast_sub (bounded_digit x),Nat.cast_one]
    unfold advance at g r ⊢
    constructor
    · linear_combination (2/3:ℝ)*g
    · linear_combination (2/3:ℝ)*r

private theorem reflect_count (n : ℕ) (x : ℝ) :
    ((digits n x).map (fun b => 1-b)).sum+(digits n x).sum=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have prev := ih (advance x)
    have bound := bounded_digit x
    simp only [digits,List.map_cons,List.sum_cons]
    omega

theorem reflected_prefixes (n : ℕ) : n≤2*(reflected n (2*f 0)).sum := by
  have h := reflected_solvent n
  have eq : 2-2*f 0=2*(1-f 0) := by ring
  unfold reflected
  rw [eq]
  have count := reflect_count n (2*(1-f 0))
  omega

open Filter Topology

private theorem limit_of_tail {w : ℕ → List ℕ} {x : ℝ}
    (tail : ∀ n, 0≤x-value (w n) ∧ x-value (w n)≤2*(2/3:ℝ)^n) :
    Tendsto (fun n => value (w n)) atTop (𝓝 x) := by
  have van : Tendsto (fun n => (2/3:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have rem : Tendsto (fun n => x-value (w n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (tail n).1) (fun n => (tail n).2) (by simpa using van.const_mul 2)
  simpa using (tendsto_const_nhds (x:=x)).sub rem

/-- Both real digit selections encode the same fixed number 2 f₀.
Their opposite credit behaviors therefore cannot be resolved from this
single real equality. -/
theorem same_real :
    Tendsto (fun n => value (digits n (2*f 0))) atTop (𝓝 (2*f 0)) ∧
    Tendsto (fun n => value (reflected n (2*f 0))) atTop (𝓝 (2*f 0)) := by
  let x := 2*f 0
  have lo : 0≤x := by dsimp [x]; linarith [(MahlerQuarter.f_bounds 0).1]
  have hi : x≤2 := by dsimp [x]; linarith [(MahlerQuarter.f_bounds 0).2]
  constructor
  · apply limit_of_tail
    intro n
    have j := (representations n x).1
    have b := remainder_bounds n lo hi
    change 0≤x-value (digits n x) ∧ x-value (digits n x)≤2*(2/3:ℝ)^n
    constructor <;> nlinarith [mul_nonneg (show 0≤(2/3:ℝ)^n by positivity) b.1,
      mul_nonneg (show 0≤(2/3:ℝ)^n by positivity) (sub_nonneg.mpr b.2)]
  · apply limit_of_tail
    intro n
    have j := (representations n (2-x)).2
    have b := remainder_bounds n (show 0≤2-x by linarith) (show 2-x≤2 by linarith)
    change 0≤x-value ((digits n (2-x)).map (fun b => 1-b)) ∧ _≤2*(2/3:ℝ)^n
    change _ ∧ x-value ((digits n (2-x)).map (fun b => 1-b))≤_
    constructor <;> nlinarith [mul_nonneg (show 0≤(2/3:ℝ)^n by positivity) b.1,
      mul_nonneg (show 0≤(2/3:ℝ)^n by positivity) (sub_nonneg.mpr b.2)]

#print axioms before_49
#print axioms same_real
#print axioms reflected_prefixes
#print axioms selected
#print axioms real_seed_disagreement
#print axioms separated
#print axioms reflected_solvent

end Antihydra.RealGreedyObstruction
