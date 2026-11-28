import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Autoproofs.BinaryKaprekar

/-- Number of ones in the ordinary binary expansion. Padding on the left changes no ones. -/
def weight (x : ℕ) : ℕ :=
  if h : x = 0 then 0 else weight (x/2) + x%2
termination_by x
decreasing_by omega

@[simp] theorem weight_zero : weight 0 = 0 := by rw [weight]; simp

theorem bit (x r : ℕ) (hr : r < 2) : weight (2*x+r) = weight x+r := by
  by_cases h : 2*x+r=0
  · have h₁ : x=0 := by omega
    have h₂ : r=0 := by omega
    simp [h₁,h₂]
  · rw [weight, dif_neg h,show (2*x+r)/2=x by omega, show (2*x+r)%2=r by omega]

theorem split_bits (x y w : ℕ) (hy : y < 2^w) :
    weight (x*2^w+y) = weight x+weight y := by
  induction w generalizing y with
  | zero =>
    have : y=0 := by simpa using hy
    simp [this]
  | succ w ih =>
    have h : x*2^(w+1)+y = 2*(x*2^w+y/2)+y%2 := by
      rw [pow_succ,← Nat.mul_assoc]; omega
    rw [h,bit _ _ (by omega),ih (y/2) (by rw [pow_succ] at hy; omega)]
    have a := bit (y/2) (y%2) (by omega)
    rw [show 2*(y/2)+y%2=y by omega] at a
    omega

theorem weight_ones (w : ℕ) : weight (2^w-1) = w := by
  induction w with
  | zero => simp
  | succ w ih =>
    have p : 0 < 2^w := by positivity
    rw [show 2^(w+1)-1 = 2*(2^w-1)+1 by rw [pow_succ]; omega,bit _ _ (by decide),ih]

private theorem small_hole (w r : ℕ) (hr : r < w) :
    weight (2^w-1-2^r) = w-1 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ w by omega)
  subst w
  have pr : 0 < 2^r := by positivity
  have pj : 0 < 2^j := by positivity
  have e : 2^(r+1+j)-1-2^r = (2^j-1)*2^(r+1)+(2^r-1) := by
    rw [pow_add,pow_succ, Nat.sub_mul]
    have hm : 2^r*2 ≤ 2^j*(2^r*2) := by nlinarith
    rw [Nat.one_mul, Nat.mul_comm (2^r*2) (2^j)]
    omega
  rw [e,split_bits _ _ _ (by rw [pow_succ]; omega),weight_ones,weight_ones]; omega

def difference (a b : ℕ) := 2^(a+b)+1-3*(2^(a-1)+2^(b-1))
theorem difference_symm (a b : ℕ) : difference a b = difference b a := by simp [difference,add_comm]

/-- The authors' fixed-width map on nonconstant binary words. -/
def step (w x : ℕ) := difference (weight x) (w-weight x)

private theorem balanced (a : ℕ) (ha : 3 ≤ a) :
    weight (difference a a) = a := by
  have p : 4 ≤ 2^a := (show (4:ℕ) ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have q : 2^a = 2*2^(a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega,pow_succ]
    omega
  have e : difference a a = (2^a-3)*2^a+1 := by
    unfold difference
    rw [pow_add, Nat.sub_mul]
    have hm : 3*2^a ≤ 2^a*2^a := by nlinarith
    omega
  rw [e,split_bits _ _ _ (by omega),show 2^a-3=2^a-1-2^1 by omega,small_hole _ _ (by omega)]
  have : weight 1=1 := by simpa using bit 0 1 (by decide)
  omega

private theorem near (a : ℕ) (ha : 3 ≤ a) :
    weight (difference a (a+1)) = a+2 := by
  have hq : 2^a = 2*2^(a-1) := by
    conv_lhs => rw [show a=(a-1)+1 by omega,pow_succ]
    omega
  have big : 9 ≤ 2^(a+2) := (show (9:ℕ) ≤ 2^4 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have pos : 1 < 2^(a-1) := (show (1:ℕ) < 2^1 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have e : difference a (a+1) = (2^(a+2)-9)*2^(a-1)+1 := by
    unfold difference
    rw [show a+(a+1)=(a+2)+(a-1) by omega,pow_add,Nat.sub_mul]
    have hm := Nat.mul_le_mul_right (2^(a-1)) big
    simp only [Nat.add_sub_cancel] at *
    omega
  rw [e,split_bits _ _ _ pos,show 2^(a+2)-9=2^(a+2)-1-2^3 by omega,small_hole _ _ (by omega)]
  have : weight 1=1 := by simpa using bit 0 1 (by decide)
  omega

private theorem singleton (b : ℕ) (hb : 5 ≤ b) : weight (difference 1 b)=b-2 := by
  have pe : 2^b=2^(b-1)*2 := by
    conv_lhs => rw [show b=(b-1)+1 by omega,pow_succ]
  have po : 2 ≤ 2^(b-2) := (show (2:ℕ) ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pe₂ : 2^(b-1)=2^(b-2)*2 := by
    conv_lhs => rw [show b-1=(b-2)+1 by omega,pow_succ]
  have e : difference 1 b=2*(2^(b-2)-1)+0 := by
    simp [difference,pow_add]; omega
  rw [e,bit _ _ (by decide),weight_ones]; omega

private theorem separated (a b : ℕ) (ha : 2 ≤ a) (hb : a+2 ≤ b) :
    weight (difference a b)=b-1 := by
  let P := 2^(a-1)
  let Q := 2^(b-a)
  let R := 2^(b-1)
  have hp : 2 ≤ P := (show (2:ℕ) ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : 4 ≤ Q := (show (4:ℕ) ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hr : R=Q*P := by
    dsimp [R,Q,P]; rw [← pow_add]; congr 1; omega
  have hd : 2^(a+b) = 4*P*R := by
    change 2^(a+b) = 2^2*2^(a-1)*2^(b-1)
    rw [← pow_add,← pow_add]; congr 1; omega
  have es : (Q-3)*P+1 < R := by
    rw [hr,Nat.sub_mul]
    have hh := Nat.mul_le_mul_right P (show 3 ≤ Q by omega)
    omega
  have e : difference a b = ((P-1)*4)*R+((Q-3)*P+1) := by
    change 2^(a+b)+1-3*(P+R)=_
    rw [hd,Nat.sub_mul, show (Q-3)*P = Q*P-3*P by rw [Nat.sub_mul],Nat.one_mul]
    have hpr : 4*R ≤ 4*P*R := by gcongr; omega
    have hh := Nat.mul_le_mul_right P (show 3 ≤ Q by omega)
    have hrem : 4*P-4 ≤ 4*P := Nat.sub_le _ _
    rw [show (P*4-4)*R=P*4*R-4*R by rw [Nat.sub_mul],Nat.mul_comm P 4]
    omega
  rw [e,split_bits _ _ (b-1) es,split_bits (Q-3) 1 (a-1) hp]
  have top := split_bits (P-1) 0 2 (by decide)
  simp only [pow_succ,pow_zero,Nat.one_mul,Nat.add_zero,weight_zero] at top
  change weight ((P-1)*4)=weight (P-1) at top
  rw [top,show weight (P-1)=a-1 from weight_ones _,show Q-3=2^(b-a)-1-2^1 by dsimp [Q]; omega,
      small_hole _ _ (by omega)]
  have : weight 1=1 := by simpa using bit 0 1 (by decide)
  omega

def Class (w a x : ℕ) := weight x=a ∨ weight x=w-a

private theorem from_class {w a x : ℕ} (ha : a ≤ w) (hx : Class w a x) :
    step w x = difference a (w-a) := by
  unfold step
  rcases hx with h | h
  · rw [h]
  · rw [h,show w-(w-a)=a by omega,difference_symm]

/-- A positive iterate, with time one denoting the first subtraction. -/
inductive Hits (w : ℕ) : ℕ → ℕ → Prop
  | next (x) : Hits w x (step w x)
  | later {x y} : Hits w (step w x) y → Hits w x y

private theorem climb (w m : ℕ) (hm : 3 ≤ m) (hw : 2*m ≤ w ∧ w ≤ 2*m+1)
    (a x : ℕ) (ha : 1 ≤ a) (ham : a ≤ m) (hx : Class w a x) :
    Hits w x (difference m (w-m)) := by
  induction h : m-a using Nat.strong_induction_on generalizing x a with
  | h t ih =>
    by_cases he : a=m
    · subst a; rw [← from_class (by omega : m ≤ w) hx]; exact .next x
    have hs := from_class (by omega : a≤w) hx
    apply Hits.later
    by_cases ha₁ : a=1
    · subst a
      have hwt : weight (step w x)=w-3 := by
        rw [hs,singleton _ (by omega)]; omega
      exact ih (m-3) (by omega) 3 (step w x) (by omega) hm (Or.inr hwt) rfl
    · have hwt : weight (step w x)=w-(a+1) := by
        rw [hs,separated _ _ (by omega) (by omega)]; omega
      exact ih (m-(a+1)) (by omega) (a+1) (step w x) (by omega) (by omega) (Or.inr hwt) rfl

private theorem starting (w m x : ℕ) (hw : 2*m ≤ w ∧ w ≤ 2*m+1)
    (hx : 0 < weight x ∧ weight x < w) : ∃ a, 1 ≤ a ∧ a ≤ m ∧ Class w a x := by
  by_cases h : weight x ≤ m
  · exact ⟨weight x,hx.1,h,Or.inl rfl⟩
  · exact ⟨w-weight x,by omega,by omega,Or.inr (by omega)⟩

/-- At every subsequent subtraction both symbols still occur. -/
theorem step_mixed {w x : ℕ} (hw : 6 ≤ w) (hx : 0 < weight x ∧ weight x < w) :
    0 < weight (step w x) ∧ weight (step w x) < w := by
  obtain ⟨a,ha,ham,hc⟩ := starting w (w/2) x (by omega) hx
  rw [from_class (by omega) hc]
  by_cases h₁ : a=1
  · subst a; rw [singleton _ (by omega)]; omega
  by_cases h₂ : w-a=a
  · rw [h₂,balanced _ (by omega)]; omega
  by_cases h₃ : w-a=a+1
  · rw [h₃,near _ (by omega)]; omega
  rw [separated _ _ (by omega) (by omega)]; omega

def evenValue (m : ℕ) := 2^(2*m)-3*2^m+1
def oddLow (m : ℕ) := 2^(2*m+1)-7*2^m+2^(m-2)+1
def oddHigh (m : ℕ) := 2^(2*m+1)-7*2^m+10*2^(m-2)+1

private theorem even_value (m : ℕ) (hm : 3 ≤ m) : difference m m = evenValue m := by
  have hp : 3 ≤ 2^m := (show (3:ℕ) ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have big : 3*2^m ≤ 2^(2*m) := by rw [two_mul,pow_add]; exact Nat.mul_le_mul_right _ hp
  have q : 2^m=2^(m-1)*2 := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
  unfold difference evenValue
  rw [← two_mul]; omega

private theorem odd_values (m : ℕ) (hm : 3 ≤ m) :
    difference (m-1) (m+2)=oddLow m ∧ difference m (m+1)=oddHigh m := by
  have hp : 7 ≤ 2^m := (show (7:ℕ) ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) hm)
  have big : 7*2^m ≤ 2^(2*m+1) := by
    rw [pow_succ,two_mul,pow_add]
    nlinarith [Nat.mul_le_mul_right (2^m) hp]
  have h₁ : 2^(m-1)=2^(m-2)*2 := by
    conv_lhs => rw [show m-1=(m-2)+1 by omega,pow_succ]
  have h₂ : 2^m=2^(m-1)*2 := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
  have h₃ := pow_succ 2 m
  simp only [difference,oddLow,oddHigh,show m-1+(m+2)=2*m+1 by omega,
    show m+(m+1)=2*m+1 by omega,show m-1-1=m-2 by omega,
    show m+2-1=m+1 by omega,Nat.add_sub_cancel]
  constructor <;> omega

theorem conjecture8_even (m x : ℕ) (hm : 3 ≤ m)
    (hx : 0 < weight x ∧ weight x < 2*m) :
    Hits (2*m) x (evenValue m) ∧ step (2*m) (evenValue m)=evenValue m := by
  obtain ⟨a,ha,ham,hc⟩ := starting (2*m) m x (by omega) hx
  have he := even_value m hm
  have diff : 2*m-m=m := by omega
  refine ⟨by simpa only [diff,he] using climb (2*m) m hm (by omega) a x ha ham hc,?_⟩
  have hwt : weight (evenValue m)=m := he ▸ balanced m hm
  simp [step,hwt,diff,he]

theorem conjecture8_odd (m x : ℕ) (hm : 3 ≤ m)
    (hx : 0 < weight x ∧ weight x < 2*m+1) :
    Hits (2*m+1) x (oddHigh m) ∧ step (2*m+1) (oddHigh m)=oddLow m ∧
    step (2*m+1) (oddLow m)=oddHigh m ∧ oddHigh m ≠ oddLow m := by
  obtain ⟨a,ha,ham,hc⟩ := starting (2*m+1) m x (by omega) hx
  obtain ⟨el,eh⟩ := odd_values m hm
  have wl : weight (oddLow m)=m+1 := by
    rw [← el,separated _ _ (by omega) (by omega)]; omega
  have wh : weight (oddHigh m)=m+2 := eh ▸ near m hm
  have d : 2*m+1-m=m+1 := by omega
  refine ⟨by simpa only [d,eh] using climb (2*m+1) m hm (by omega) a x ha ham hc,?_,?_,?_⟩
  · rw [step,wh,show 2*m+1-(m+2)=m-1 by omega,difference_symm,el]
  · rw [step,wl,show 2*m+1-(m+1)=m by omega,difference_symm,eh]
  · intro e; rw [e,wl] at wh; omega

end Autoproofs.BinaryKaprekar
