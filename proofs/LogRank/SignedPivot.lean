import proofs.LogRank.IntegerRankReduction
import Mathlib.Tactic

/-! Orient each signed rectangle by complementing either, both, or
neither side, so that its two-input interaction has positive sign. The
remaining terms depend only on one party's input. -/

namespace LogRank.SignedPivot

open Finset

variable {X Y I : Type*} [Fintype I]

def hits (R : I→X→Bool) (C : I→Y→Bool) (x : X) (y : Y) : Finset I :=
  univ.filter (fun i ↦ R i x=true ∧ C i y=true)

def flag (b : Bool) : ℤ := if b then 1 else 0

def value (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (x : X) (y : Y) : ℤ :=
  ∑ i, (if neg i then (-1:ℤ) else 1)*flag (R i x)*flag (C i y)

def colBit (neg a : Bool) : Bool := if neg then !a else a

def weight (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool)
    (P : Finset X) (Q : Finset Y) (i : I) (a : Bool) : ℕ :=
  (P.filter (fun x ↦ R i x=a)).card * (Q.filter (fun y ↦ C i y=colBit (neg i) a)).card

/-- Sum of the smaller of the two compatible rectangle areas, before
dividing by the area of the current input rectangle. -/
def mass (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (P : Finset X) (Q : Finset Y) : ℕ :=
  ∑ i,min (weight R C neg P Q i false) (weight R C neg P Q i true)

private theorem two_bits (n a b c : Bool) :
    flag (b==a)*flag (c==colBit n a) =
      (if n then (-1:ℤ) else 1)*flag b*flag c +
      (flag (b==a)*flag (false==colBit n a)-flag (false==a)*flag (false==colBit n a)) +
      flag (false==a)*flag (c==colBit n a) := by
  cases n <;> cases a <;> cases b <;> cases c <;> decide

private theorem cost (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (a : I→Bool)
    (P : Finset X) (Q : Finset Y) :
    (∑ x∈P,∑ y∈Q,(hits (fun i x ↦ R i x==a i) (fun i y ↦ C i y==colBit (neg i) (a i)) x y).card)
      = ∑ i,weight R C neg P Q i (a i) := by
  classical
  let f (i : I) (x : X) := if R i x=a i then (1:ℕ) else 0
  let g (i : I) (y : Y) := if C i y=colBit (neg i) (a i) then (1:ℕ) else 0
  have eval (x : X) (y : Y) :
      (hits (fun i x ↦ R i x==a i) (fun i y ↦ C i y==colBit (neg i) (a i)) x y).card =
      ∑ i,f i x*g i y := by
    trans ∑ i, if ((R i x==a i)=true ∧ (C i y==colBit (neg i) (a i))=true) then (1:ℕ) else 0
    · simp only [hits,Finset.sum_boole,Nat.cast_id]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : R i x=a i <;> by_cases j : C i y=colBit (neg i) (a i) <;> simp [f,g,h,j]
  simp_rw [eval]
  calc
    _ = ∑ x∈P,∑ i,∑ y∈Q,f i x*g i y :=
      Finset.sum_congr rfl (fun x _ ↦ Finset.sum_comm)
    _ = ∑ i,∑ x∈P,∑ y∈Q,f i x*g i y := Finset.sum_comm
    _ = _ := by simp only [←Finset.mul_sum,←Finset.sum_mul,f,g,Finset.sum_boole,Nat.cast_id,weight]

/-- An orientation simultaneously attains the minimum total area and
has integer row and column offsets that hold on every input. -/
theorem normalize (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (P : Finset X) (Q : Finset Y) :
    ∃ (U : I→X→Bool) (V : I→Y→Bool) (u : X→ℤ) (v : Y→ℤ),
      (∀ x y,((hits U V x y).card : ℤ)=value R C neg x y+u x+v y) ∧
      (∑ x∈P,∑ y∈Q,(hits U V x y).card)=mass R C neg P Q := by
  classical
  let w := weight R C neg P Q
  let a (i : I) := if w i false ≤ w i true then false else true
  let b (i : I) := colBit (neg i) (a i)
  let U (i : I) (x : X) := R i x==a i
  let V (i : I) (y : Y) := C i y==b i
  refine ⟨U,V,(fun x ↦ ∑ i,(flag (U i x)*flag (false==b i)-flag (false==a i)*flag (false==b i))),
    (fun y ↦ ∑ i,flag (false==a i)*flag (V i y)),?_,?_⟩
  · intro x y
    have one (i : I) : (if U i x=true ∧ V i y=true then (1:ℤ) else 0) = flag (U i x)*flag (V i y) := by
      cases (U i x) <;> cases (V i y) <;> decide
    dsimp only
    rw [hits,←Finset.sum_boole (α:=ℤ),value,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ (one i).trans (two_bits (neg i) (a i) (R i x) (C i y)))
  · rw [show (∑ x∈P,∑ y∈Q,(hits U V x y).card)=_ from cost R C neg a P Q]
    apply Finset.sum_congr rfl
    intro i _
    change w i (a i) = min (w i false) (w i true)
    by_cases h : w i false≤w i true <;> simp [a,h,min_def]

end LogRank.SignedPivot
