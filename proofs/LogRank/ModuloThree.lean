import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Contrapose

namespace LogRank

def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def weight : (n : ℕ) → (Cube n → Bool) → ℕ
  | 0, f => (f ()).toNat
  | n+1, f => weight n (fun x => f (false, x)) + weight n (fun x => f (true, x))

theorem weight_mono (n : ℕ) (f g : Cube n → Bool)
    (h : ∀ x, f x = true → g x = true) : weight n f ≤ weight n g := by
  induction n with
  | zero =>
    have := h (); cases hf : f () <;> cases hg : g () <;> simp_all [weight]
  | succ n ih =>
    exact Nat.add_le_add (ih _ _ (fun x => h (false,x))) (ih _ _ (fun x => h (true,x)))

inductive Sign where
  | zero | pos | neg
  deriving DecidableEq

def Sign.val : Sign → Int
  | .zero => 0
  | .pos => 1
  | .neg => -1

def Coeff : ℕ → Type
  | 0 => Unit
  | n+1 => Sign × Coeff n

def value : (n : ℕ) → Coeff n → Cube n → Int
  | 0, _, _ => 0
  | n+1, (s,a), (b,x) => value n a x + if b then s.val else 0

def RCoeff : ℕ → Type
  | 0 => Unit
  | n+1 => ℝ × RCoeff n

noncomputable def realValue : (n : ℕ) → RCoeff n → Cube n → ℝ
  | 0, _, _ => 0
  | n+1, (t,a), (b,x) => realValue n a x + if b then t else 0

noncomputable def liftCoeffs : (n : ℕ) → Coeff n → RCoeff n
  | 0, _ => ()
  | n+1, (s,a) => (s.val,liftCoeffs n a)

theorem lift_value (n : ℕ) (a : Coeff n) (x : Cube n) :
    realValue n (liftCoeffs n a) x = (value n a x : ℝ) := by
  induction n with
  | zero => simp [value,realValue]
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨b,x⟩ := x
    cases b <;> simp [value,realValue,liftCoeffs,ih]

noncomputable def zeros : (n : ℕ) → RCoeff n
  | 0 => ()
  | n+1 => (0,zeros n)

namespace ModuloThree

def positive : (n : ℕ) → Coeff n → ℕ
  | 0, _ => 0
  | n+1, (s,a) => positive n a + if s = .pos then 1 else 0

def negative : (n : ℕ) → Coeff n → ℕ
  | 0, _ => 0
  | n+1, (s,a) => negative n a + if s = .neg then 1 else 0

def unused : (n : ℕ) → Coeff n → ℕ
  | 0, _ => 0
  | n+1, (s,a) => unused n a + if s = .zero then 1 else 0

theorem counts_total (n : ℕ) (a : Coeff n) :
    unused n a + (positive n a + negative n a) = n := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨s,a⟩ := a; have h := ih a; cases s <;> simp [unused,positive,negative] <;> omega

def fiber : ℕ → Int → ℕ
  | 0, t => if t % 3 = 0 then 1 else 0
  | k+1, t => fiber k t + fiber k (t-1)

def modular (n : ℕ) (a : Coeff n) (t : Int) (x : Cube n) :=
  decide ((t-value n a x) % 3 = 0)

theorem fiber_count (n : ℕ) (a : Coeff n) (t : Int) :
    weight n (modular n a t) = 2^unused n a *
      fiber (positive n a + negative n a) (t + negative n a) := by
  induction n generalizing t with
  | zero => by_cases ht : t % 3 = 0 <;> simp [weight,modular,value,unused,positive,negative,fiber,ht]
  | succ n ih =>
    obtain ⟨s,a⟩ := a
    have step : weight (n+1) (modular (n+1) (s,a) t) =
        weight n (modular n a t) + weight n (modular n a (t - s.val)) := by
      have alg (x y z : Int) : x-(y+z) = (x-z)-y := by omega
      simp [weight, modular, value,alg]; rfl
    rw [step,ih,ih]
    cases s with
    | zero => simp [unused,positive,negative,Sign.val,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
    | pos =>
      simp [unused,positive,negative,Sign.val,Nat.succ_add,fiber,Nat.mul_add]
      congr 1; omega
    | neg =>
      simp [unused,positive,negative,Sign.val,Nat.add_assoc,fiber,Nat.mul_add]
      have he (v : Int) : t+(v+1)-1 = t+v := by omega
      have he' (v : Int) : t+1+v = t+(v+1) := by omega
      rw [he,he',Nat.add_comm]

theorem fiber_period (k : ℕ) (a b : Int) (h : a % 3 = b % 3) : fiber k a = fiber k b := by
  induction k generalizing a b with
  | zero => simp [fiber,h]
  | succ k ih => simp only [fiber,ih a b h,ih (a-1) (b-1) (by omega : (a-1) % 3 = (b-1) % 3)]

theorem five_fiber (t : Int) : fiber 5 t ≤ 11 := by
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with h|h|h
  · rw [fiber_period 5 t 0 (by simpa using h)]; decide
  · rw [fiber_period 5 t 1 (by simpa using h)]; decide
  · rw [fiber_period 5 t 2 (by simpa using h)]; decide

theorem many_fiber (k : ℕ) (h : 5 ≤ k) (t : Int) : 32 * fiber k t ≤ 11 * 2^k := by
  induction k, h using Nat.le_induction generalizing t with
  | base => have hh := five_fiber t; norm_num; omega
  | succ k hk ih =>
    have a := ih t; have b := ih (t-1)
    rw [fiber,Nat.pow_succ]; omega

theorem signs_small (n : ℕ) (a : Coeff n)
    (h : 11*2^n < 32*weight n (modular n a 0)) : positive n a ≤ 2 ∧ negative n a ≤ 2 := by
  let p := positive n a
  let m := negative n a
  have cc := counts_total n a
  have hh : 11*2^(p+m) < 32*fiber (p+m) m := by
    rw [fiber_count,zero_add] at h
    have hp : 2^n = 2^unused n a * 2^(positive n a+negative n a) :=
      (congrArg (fun t : ℕ => (2:ℕ)^t) cc).symm.trans (Nat.pow_add ..)
    rw [hp] at h
    exact (Nat.lt_of_mul_lt_mul_left (a := 2^unused n a) (by
      dsimp [p,m]; simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h))
  have small : p+m ≤ 4 := by
    by_contra big; have h5 : 5 ≤ p+m := Nat.lt_of_not_ge big
    exact (Nat.not_lt_of_ge (many_fiber _ h5 m)) hh
  have hp : p ≤ 4 := by omega
  have hm : m ≤ 4 := by omega
  change p ≤ 2 ∧ m ≤ 2
  clear_value p m
  interval_cases p <;> interval_cases m <;> revert hh small <;> decide

theorem values_bounded (n : ℕ) (a : Coeff n) (x : Cube n) :
    -(negative n a : Int) ≤ value n a x ∧ value n a x ≤ (positive n a : Int) := by
  induction n with
  | zero => simp [value,positive,negative]
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨b,x⟩ := x; have h := ih a x
    cases s <;> cases b <;> simp [value,positive,negative,Sign.val] <;> omega

/-- Any ternary linear relation on more than eleven thirty-seconds of a cube
lifts to an integer linear relation with the same signed coefficients. -/
theorem dense_modular_lifts (n : ℕ) (R : Cube n → Bool) (a : Coeff n)
    (hd : 11*2^n < 32*weight n R)
    (hR : ∀x, R x = true → modular n a 0 x = true) :
    ∀x, R x = true → value n a x = 0 := by
  have hm := weight_mono n R _ hR
  obtain ⟨hp,hn⟩ := signs_small n a (by omega)
  intro x hx
  have b := values_bounded n a x; have h := hR x hx
  simp [modular] at h; omega

def FCoeff : ℕ → Type
  | 0 => Unit
  | n+1 => ZMod 3 × FCoeff n

def fzero : (n : ℕ) → FCoeff n
  | 0 => ()
  | n+1 => (0,fzero n)

def fv : (n : ℕ) → FCoeff n → Cube n → ZMod 3
  | 0,_,_ => 0
  | n+1,(s,a),(b,x) => fv n a x + if b then s else 0

def lift3 : (n : ℕ) → Coeff n → FCoeff n
  | 0, _ => ()
  | n+1, (s,a) => (s.val,lift3 n a)

theorem lift3_surj (n : ℕ) (a : FCoeff n) : ∃s, lift3 n s = a := by
  induction n with
  | zero => cases a; exact ⟨(),rfl⟩
  | succ n ih =>
    obtain ⟨t,a⟩ := a; obtain ⟨b,hb⟩ := ih a
    have sign : ∃s : Sign, (s.val : ZMod 3)=t := by
      fin_cases t
      · exact ⟨.zero,by decide⟩
      · exact ⟨.pos,by decide⟩
      · exact ⟨.neg,by decide⟩
    obtain ⟨s,hs⟩ := sign; exact ⟨(s,b),by simp [lift3,hs,hb]⟩

theorem lift3_value (n : ℕ) (a : Coeff n) (x : Cube n) :
    fv n (lift3 n a) x = (value n a x : ZMod 3) := by
  induction n with
  | zero => simp [fv,value]
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨b,x⟩ := x; cases b <;> simp [fv,value,lift3,ih]

theorem zero_transfer (n : ℕ) (a : Coeff n) (h : liftCoeffs n a = zeros n) :
    lift3 n a = fzero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,a⟩ := a
    obtain ⟨hs,ha⟩ := Prod.ext_iff.mp h
    change (s.val : ℝ) = 0 at hs
    have hs' : s = .zero := by cases s <;> norm_num [Sign.val] at *
    simp [lift3,fzero,hs',Sign.val,ih _ ha]

/-- Full row span, expressed as triviality of its annihilator. -/
def FullReal (n : ℕ) (R : Cube n → Bool) := ∀a : RCoeff n,
  (∀x, R x=true → realValue n a x = 0) → a = zeros n

def FullThree (n : ℕ) (R : Cube n → Bool) := ∀a : FCoeff n,
  (∀x, R x=true → fv n a x = 0) → a = fzero n

/-- A full-dimensional family of binary row profiles above the sharp
11/32-density threshold remains full-dimensional over the field of three elements. -/
theorem rank_mod_three (n : ℕ) (R : Cube n → Bool) (hd : 11*2^n < 32*weight n R)
    (hreal : FullReal n R) : FullThree n R := by
  intro a ha
  obtain ⟨s,rfl⟩ := lift3_surj n a
  have base := dense_modular_lifts n R s hd (fun x hx => by
    have hh := ha x hx; rw [lift3_value,ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    have mod : value n s x % 3 = 0 := Int.emod_eq_zero_of_dvd hh
    simp [modular]; omega)
  have hc := hreal (liftCoeffs n s) (fun x hx => by rw [lift_value,base x hx]; simp)
  exact zero_transfer n s hc

def ones5 : Coeff 5 := (.pos,.pos,.pos,.pos,.pos,())
def exampleRows := modular 5 ones5 0

theorem example_card : weight 5 exampleRows = 11 := by decide

theorem example_mod_three : ¬FullThree 5 exampleRows := by
  intro h
  have vanish : ∀x, exampleRows x = true → fv 5 (lift3 5 ones5) x=0 := by
    intro x hx
    simp only [exampleRows,modular,decide_eq_true_eq,zero_sub] at hx
    rw [lift3_value,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (3 : Int) ∣ value 5 ones5 x
    apply Int.dvd_of_emod_eq_zero; omega
  have first : (1 : ZMod 3) = 0 := congrArg Prod.fst (h _ vanish)
  exact (by decide : (1 : ZMod 3) ≠ 0) first

theorem example_real : FullReal 5 exampleRows := by
  rintro ⟨a,b,c,d,e,⟨⟩⟩ h
  have h1 := h (true,true,true,false,false,()) (by decide)
  have h2 := h (true,true,false,true,false,()) (by decide)
  have h3 := h (true,true,false,false,true,()) (by decide)
  have h4 := h (true,false,true,true,false,()) (by decide)
  have h5 := h (false,true,true,true,false,()) (by decide)
  simp [realValue] at h1 h2 h3 h4 h5
  have aa : a=0 := by linarith
  have bb : b=0 := by linarith
  have cc : c=0 := by linarith
  have dd : d=0 := by linarith
  have ee : e=0 := by linarith
  simp [zeros,aa,bb,cc,dd,ee]

theorem seven_fiber (t : Int) : fiber 7 t ≤ 43 := by
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with h|h|h
  · rw [fiber_period 7 t 0 (by simpa using h)]; decide
  · rw [fiber_period 7 t 1 (by simpa using h)]; decide
  · rw [fiber_period 7 t 2 (by simpa using h)]; decide

theorem seven_or_more (k : ℕ) (h : 7 ≤ k) (t : Int) : 128 * fiber k t ≤ 43 * 2^k := by
  induction k, h using Nat.le_induction generalizing t with
  | base => have hh := seven_fiber t; norm_num; omega
  | succ k hk ih =>
    have a := ih t; have b := ih (t-1)
    rw [fiber,Nat.pow_succ]; omega

def Extremal (p m : ℕ) :=
  (p+m=5 ∧ (m=0 ∨ m=2 ∨ m=3 ∨ m=5)) ∨ (p+m=6 ∧ (m=0 ∨ m=3 ∨ m=6))

/-- Above 43/128 density, a mod-three relation that fails to lift must have
one of the extremal five- or six-coordinate supports. The entire containing
modular hyperplane then occupies exactly 11/32 of the unrestricted cube. -/
theorem stability (n : ℕ) (R : Cube n → Bool) (a : Coeff n)
    (hd : 43*2^n < 128*weight n R)
    (hR : ∀x, R x=true → modular n a 0 x = true)
    (no_lift : ∃x, R x=true ∧ value n a x ≠ 0) :
    Extremal (positive n a) (negative n a) ∧
    32*weight n (modular n a 0) = 11*2^n := by
  let p := positive n a
  let m := negative n a
  have counts : 2^n = 2^unused n a * 2^(p+m) :=
    (congrArg (fun t : ℕ => (2:ℕ)^t) (counts_total n a)).symm.trans (Nat.pow_add ..)
  have hh : 43*2^(p+m) < 128*fiber (p+m) m := by
    have hm := weight_mono n R _ hR
    have h : 43*2^n < 128*weight n (modular n a 0) := by omega
    rw [fiber_count,zero_add,counts] at h
    exact Nat.lt_of_mul_lt_mul_left (a := 2^unused n a) (by
      dsimp [p,m] at *; simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h)
  have small : p+m ≤ 6 := by
    by_contra big; exact (Nat.not_lt_of_ge (seven_or_more _ (Nat.lt_of_not_ge big) m)) hh
  have largeSigns : 3 ≤ p ∨ 3 ≤ m := by
    obtain ⟨x,hx,hne⟩ := no_lift
    have hval := values_bounded n a x
    change -(m:Int) ≤ value n a x ∧ value n a x ≤ (p:Int) at hval
    have hm := hR x hx; simp [modular] at hm; omega
  have cert (p m : ℕ) (hs : p+m≤6) (hl : 3≤p ∨ 3≤m)
      (hd' : 43*2^(p+m)<128*fiber (p+m) m) :
      Extremal p m ∧ 32*fiber (p+m) m = 11*2^(p+m) := by
    have h1 : p≤6 := by omega
    have h2 : m≤6 := by omega
    interval_cases p <;> interval_cases m <;> revert hs hl hd' <;> unfold Extremal <;> decide
  obtain ⟨hex,hf⟩ := cert p m small largeSigns hh
  refine ⟨hex,?_⟩; rw [fiber_count,zero_add,counts]
  change 32*(2^unused n a * fiber (p+m) m) = 11*(2^unused n a*2^(p+m))
  calc
    _ = 2^unused n a * (32*fiber (p+m) m) := by ac_rfl
    _ = 2^unused n a * (11*2^(p+m)) := by rw [hf]
    _ = _ := by ac_rfl

def ones7 : Coeff 7 := (.pos,.pos,.pos,.pos,.pos,.pos,.pos,())
def edgeRows := modular 7 ones7 0

theorem edge_card : weight 7 edgeRows = 43 := by decide

theorem edge_modulo_three : ¬FullThree 7 edgeRows := by
  intro h
  have vanish : ∀x, edgeRows x=true → fv 7 (lift3 7 ones7) x=0 := by
    intro x hx; simp only [edgeRows,modular,decide_eq_true_eq,zero_sub] at hx
    rw [lift3_value,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (3 : Int) ∣ value 7 ones7 x; apply Int.dvd_of_emod_eq_zero; omega
  have first : (1 : ZMod 3)=0 := congrArg Prod.fst (h _ vanish)
  exact (by decide : (1 : ZMod 3) ≠ 0) first

theorem edge_seven_nonzero : positive 7 ones7 = 7 ∧ negative 7 ones7 = 0 := by decide

theorem edge_real : FullReal 7 edgeRows := by
  rintro ⟨a,b,c,d,e,f,g,⟨⟩⟩ h
  have h1 := h (true,true,true,false,false,false,false,()) (by decide)
  have h2 := h (true,true,false,true,false,false,false,()) (by decide)
  have h3 := h (true,true,false,false,true,false,false,()) (by decide)
  have h4 := h (true,false,true,true,false,false,false,()) (by decide)
  have h5 := h (false,true,true,true,false,false,false,()) (by decide)
  have h6 := h (true,true,false,false,false,true,false,()) (by decide)
  have h7 := h (true,true,false,false,false,false,true,()) (by decide)
  simp [realValue] at h1 h2 h3 h4 h5 h6 h7
  have aa : a=0 := by linarith
  have bb : b=0 := by linarith
  have cc : c=0 := by linarith
  have dd : d=0 := by linarith
  have ee : e=0 := by linarith
  have ff : f=0 := by linarith
  have gg : g=0 := by linarith
  simp [zeros,aa,bb,cc,dd,ee,ff,gg]

#print axioms stability
#print axioms edge_real
#print axioms edge_modulo_three
#print axioms edge_card
#print axioms rank_mod_three
#print axioms example_real
#print axioms example_mod_three
#print axioms example_card
end ModuloThree
end LogRank
