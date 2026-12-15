import proofs.LogRank.UniversalCompletion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Both players hold full binary trees. At each level equal current bits choose
the left children and differing bits choose the right children. The two terminal
signs determine the answer. For every physical row, the scaled correlation with
a fresh row has the moment generating function of signed leaves in a critical
binary branching process. The same holds for columns by symmetry. -/

namespace LogRank.BranchingAnchorTable

open Finset UniversalCompletion
noncomputable section

def Input : ℕ→Type
  | 0 => Bool
  | n+1 => Bool × Input n × Input n

instance inputFintype : (n : ℕ)→Fintype (Input n)
  | 0 => inferInstanceAs (Fintype Bool)
  | n+1 => letI := inputFintype n; inferInstanceAs (Fintype (Bool × Input n × Input n))

instance inputInhabited : (n : ℕ)→Inhabited (Input n)
  | 0 => inferInstanceAs (Inhabited Bool)
  | n+1 => letI := inputInhabited n; inferInstanceAs (Inhabited (Bool × Input n × Input n))

def signBit (b : Bool) : ℝ := if b then -1 else 1

def table : (n : ℕ) → Input n → Input n → ℝ
  | 0,x,y => signBit x * signBit y
  | n+1,x,y => if x.1=y.1 then table n x.2.1 y.2.1 else table n x.2.2 y.2.2

def mean {A : Type*} [Fintype A] (f : A→ℝ) : ℝ := (∑ x,f x)/(Fintype.card A : ℝ)

theorem mean_bool (f : Bool→ℝ) : mean f=(f false+f true)/2 := by
  simp [mean,Fintype.sum_bool]; ring

theorem mean_zero_input (f : Input 0→ℝ) : mean f=(f false+f true)/2 := mean_bool f

@[simp] theorem mean_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    mean (fun _ : A ↦ c)=c := by
  have hn : (Fintype.card A : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean,nsmul_eq_mul,hn]

theorem mean_lmul {A : Type*} [Fintype A] (c : ℝ) (f : A→ℝ) :
    mean (fun x ↦ c*f x)=c*mean f := by
  unfold mean; rw [←Finset.mul_sum]; ring

theorem mean_rmul {A : Type*} [Fintype A] (c : ℝ) (f : A→ℝ) :
    mean (fun x ↦ f x*c)=mean f*c := by
  unfold mean; rw [←Finset.sum_mul]; ring

theorem mean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A×B→ℝ) :
    mean f=mean (fun a ↦ mean (fun b ↦ f (a,b))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,←Finset.sum_mul]; ring

theorem mean_node (n : ℕ) (f : Input (n+1)→ℝ) :
    mean f=(mean (fun u ↦ mean (fun v ↦ f (false,u,v)))+
      mean (fun u ↦ mean (fun v ↦ f (true,u,v))))/2 := by
  change mean (A:=Bool×Input n×Input n) f=_
  rw [mean_prod,mean_bool,mean_prod,mean_prod]

theorem symmetric (n : ℕ) (x y : Input n) : table n x y=table n y x := by
  induction n with
  | zero => exact mul_comm _ _
  | succ n ih =>
    by_cases e:x.1=y.1
    · simp only [table,if_pos e,if_pos e.symm]; apply ih
    · simp only [table,if_neg e,if_neg (Ne.symm e)]; apply ih

theorem signs (n : ℕ) (x y : Input n) : table n x y=1 ∨ table n x y= -1 := by
  induction n with
  | zero => cases x <;> cases y <;> norm_num [signBit,table]
  | succ n ih => unfold table; split <;> apply ih

@[simp] theorem balance (n : ℕ) (x : Input n) : mean (table n x)=0 := by
  induction n with
  | zero => cases x <;> norm_num [mean_zero_input,table,signBit]
  | succ n ih =>
    obtain ⟨bit,u,v⟩ := x
    rw [mean_node]
    cases bit <;> simp [table,ih]

def corr (n : ℕ) (x z : Input n) := mean (fun y ↦ table n x y*table n z y)

theorem corr_zero (x z : Input 0) : corr 0 x z=signBit x*signBit z := by
  cases x <;> cases z <;> norm_num [corr,mean_zero_input,table,signBit]

theorem corr_succ (n : ℕ) (x z : Input (n+1)) :
    corr (n+1) x z=if x.1=z.1 then (corr n x.2.1 z.2.1+corr n x.2.2 z.2.2)/2 else 0 := by
  obtain ⟨bx,u,v⟩ := x; obtain ⟨bz,s,t⟩ := z
  unfold corr
  rw [mean_node]
  cases bx <;> cases bz <;> simp [table,mean_lmul,mean_rmul,balance,add_comm]

theorem corr_le_one (n : ℕ) (x z : Input n) : corr n x z≤1 := by
  induction n with
  | zero => cases x <;> cases z <;> norm_num [corr_zero,signBit]
  | succ n ih =>
    rw [corr_succ]; split
    · linarith [ih x.2.1 z.2.1,ih x.2.2 z.2.2]
    · norm_num

theorem corr_self (n : ℕ) (x : Input n) : corr n x x=1 := by
  induction n with
  | zero => cases x <;> norm_num [corr_zero,signBit]
  | succ n ih => rw [corr_succ,if_pos rfl,ih,ih]; norm_num

theorem corr_eq_one (n : ℕ) (x z : Input n) (eq : corr n x z=1) : x=z := by
  induction n with
  | zero => cases x <;> cases z <;> norm_num [corr_zero,signBit] at *
  | succ n ih =>
    obtain ⟨bit,u,v⟩ := x
    obtain ⟨bit',s,t⟩ := z
    rw [corr_succ] at eq
    by_cases e:bit=bit'
    · subst bit'
      simp at eq
      have eu := ih u s (by linarith [corr_le_one n v t,corr_le_one n u s])
      have ev := ih v t (by linarith [corr_le_one n v t,corr_le_one n u s])
      rw [eu,ev]
    · simp [e] at eq

theorem injective_rows (n : ℕ) : Function.Injective (table n) := by
  intro x z eq
  apply corr_eq_one
  simpa only [corr,eq] using corr_self n z

/-- Both players have exactly this many distinct profiles, by symmetry and injectivity. -/
theorem input_card (n : ℕ) : Fintype.card (Input n)=2^(2^(n+1)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Bool×Input n×Input n)=_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,ih,←pow_add]
    rw [show 2*(2^(2^(n+1)-1+(2^(n+1)-1)))=2^(2^(n+1)-1+(2^(n+1)-1)+1) by rw [pow_succ (2:ℕ) (2^(n+1)-1+(2^(n+1)-1)),Nat.mul_comm]]
    congr 1
    have := Nat.two_pow_pos (n+1)
    rw [show n+1+1=(n+1)+1 by rfl,pow_succ (2:ℕ) (n+1)]
    omega

/-- The scalar moment generating function is independent of the physical anchor. -/
def mgf : ℕ→ℝ→ℝ
  | 0,t => Real.cosh t
  | n+1,t => (1+(mgf n t)^2)/2

theorem anchor_mgf (n : ℕ) (x : Input n) (t : ℝ) :
    mean (fun z ↦ Real.exp (t*(2:ℝ)^n*corr n x z))=mgf n t := by
  induction n with
  | zero =>
    cases x <;> simp [mean_zero_input,corr_zero,signBit,mgf,Real.cosh_eq,add_comm]
  | succ n ih =>
    obtain ⟨bit,u,v⟩ := x
    rw [mean_node]
    have splitexp (s t' : ℝ) : Real.exp (t*2^(n+1)*((s+t')/2))=
        Real.exp (t*2^n*s)*Real.exp (t*2^n*t') := by
      rw [←Real.exp_add,pow_succ]; congr 1; ring
    cases bit <;> simp [corr_succ,splitexp,mean_lmul,mean_rmul,ih,mgf,pow_two,add_comm]

/-- Each level costs two bits to select the child, and the last signs
cost two more to produce the public output. -/
theorem protocol (n : ℕ) : ∃ p : Protocol (Input n) (Input n),p.cost≤2*n+2 ∧
    ∀ x y,p.eval x y=if table n x y=1 then 1 else 0 := by
  induction n with
  | zero =>
    let row (b : Bool) : Protocol (Input 0) (Input 0) :=
      .bob (fun y ↦ decide (b=y)) (.leaf 1) (.leaf 0)
    refine ⟨.alice (fun x ↦ x) (row true) (row false),by simp [row,Protocol.cost],?_⟩
    intro x y
    cases x <;> cases y <;> norm_num [row,Protocol.eval,table,signBit]
  | succ n ih =>
    obtain ⟨p,depth,ok⟩ := ih
    let left := p.restrict (fun x : Input (n+1) ↦ x.2.1) (fun y : Input (n+1) ↦ y.2.1)
    let right := p.restrict (fun x : Input (n+1) ↦ x.2.2) (fun y : Input (n+1) ↦ y.2.2)
    let choose (b : Bool) : Protocol (Input (n+1)) (Input (n+1)) :=
      .bob (fun y ↦ decide (b=y.1)) left right
    refine ⟨.alice (fun x ↦ x.1) (choose true) (choose false),?_,?_⟩
    · simp [choose,left,right,Protocol.cost,Protocol.cost_restrict]; omega
    · rintro ⟨bx,u,v⟩ ⟨by',s,t⟩
      cases bx <;> cases by' <;> simp [choose,left,right,Protocol.eval,Protocol.eval_restrict,ok,table]

end
end LogRank.BranchingAnchorTable
