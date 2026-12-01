import proofs.LogRank.RankOverlapBudget

/-! An imbalance-sensitive rank budget. A large child needs to lose
only a 1/k fraction of the smaller child's rank. The k-th power of
effective rank then bounds the number of terminal leaves. -/

namespace LogRank.RelativeRankBudget

open RankOverlapBudget (weight)

/-- The constant and linear terms in the binomial expansion. -/
private theorem first_terms (n b h : ℕ) :
    b^(n+1)+(n+1)*b^n*h≤(b+h)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (b^(n+1)+(n+1)*b^n*h)*(b+h) := by
        have id : (b^(n+1)+(n+1)*b^n*h)*(b+h) =
          (b^(n+1+1)+(n+1+1)*b^(n+1)*h)+(n+1)*b^n*h^2 := by ring
        rw [id]
        exact Nat.le_add_right _ _
      _ ≤ (b+h)^(n+1)*(b+h) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ ..).symm

private theorem ordered (k r a b : ℕ) (hk : 0<k) (order : a≤b)
    (cover : a+k*b≤k*r) : a^k+b^k≤r^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  change a+(j+1)*b≤(j+1)*r at cover
  let h := r-b
  have rb : b≤r := Nat.le_of_mul_le_mul_left (c:=j+1) (by omega) (Nat.succ_pos j)
  have add : b+h=r := Nat.add_sub_of_le rb
  have fit : a≤(j+1)*h := by dsimp [h]; rw [Nat.mul_sub]; omega
  have small : a^(j+1)≤(j+1)*b^j*h := by
    rw [pow_succ]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left order j) fit).trans_eq (by ring)
  exact (Nat.add_le_add_right small _).trans ((Nat.add_comm ..).trans_le ((first_terms j b h).trans_eq (by rw [add])))

/-- The unshifted power criterion in a symmetric form. -/
theorem split (k r a b : ℕ) (hk : 0<k)
    (cover : min a b+k*max a b≤k*r) : a^k+b^k≤r^k := by
  rcases Nat.le_total a b with h|h
  · exact ordered k r a b hk h (by simpa only [min_eq_left h,max_eq_right h] using cover)
  · rw [Nat.add_comm]
    exact ordered k r b a hk h (by simpa only [min_eq_right h,max_eq_left h] using cover)

private theorem shifted_ordered (w k r a b : ℕ) (hk : 0<k) (hard : w+1<r) (order : a≤b)
    (down : b<r) (gap : a≤w+k*(r-b)) : weight w a^k+weight w b^k≤weight w r^k := by
  apply ordered k _ _ _ hk (by unfold weight; omega)
  by_cases small:a≤w+1
  · have one : weight w a = 1 := by unfold weight; omega
    have grows : weight w b+1≤weight w r := by unfold weight; omega
    have scaled := Nat.mul_le_mul_left k grows
    rw [Nat.mul_succ] at scaled
    rw [one]
    omega
  · have ra : weight w a=a-w := by unfold weight; omega
    have rb : weight w b=b-w := by unfold weight; omega
    have rr : weight w r=r-w := by unfold weight; omega
    rw [ra,rb,rr]
    have delta : a-w≤k*(r-b) := by omega
    calc
      _ ≤ k*(r-b)+k*(b-w) := Nat.add_le_add_right delta _
      _ = k*(r-w) := by rw [←Nat.mul_add]; congr 1; omega

/-- The cutoff w is paid once on the smaller child. Above that cutoff
the larger child must lose at least a 1/k fraction of the smaller
child's excess over w. Both child ranks must decrease strictly. -/
theorem shifted (w k r a b : ℕ) (hk : 0<k) (hard : w+1<r) (left : a<r) (right : b<r)
    (gap : min a b≤w+k*(r-max a b)) : weight w a^k+weight w b^k≤weight w r^k := by
  rcases Nat.le_total a b with h|h
  · exact shifted_ordered w k r a b hk hard h right (by simpa only [min_eq_left h,max_eq_right h] using gap)
  · rw [Nat.add_comm]
    exact shifted_ordered w k r b a hk hard h left (by simpa only [min_eq_right h,max_eq_left h] using gap)

/-- Convert a bound on the child rank sum into the relative criterion.
It is enough for the defect u to occupy at most a (k−1)/k fraction
of the smaller child, plus w/k. -/
theorem gap_of_defect (w k r a b u : ℕ) (hk : 0<k) (sum : a+b≤r+u)
    (defect : k*u≤w+(k-1)*min a b) : min a b≤w+k*(r-max a b) := by
  have m : min a b≤(r-max a b)+u := by omega
  have times := Nat.mul_le_mul_left k m
  rw [Nat.mul_add] at times
  have parts : (k-1)*min a b+min a b=k*min a b := by
    rw [←Nat.succ_mul,show (k-1).succ=k by omega]
  omega

/-- A directly witnessed loss G on both children replaces the smaller
child's rank in the defect test. -/
theorem gap_of_gain (w k r a b u G : ℕ) (hk : 0<k) (sum : a+b≤r+u)
    (loss : max a b+G≤r) (defect : u≤w+(k-1)*G) : min a b≤w+k*(r-max a b) := by
  let h := r-max a b
  have small : min a b≤h+u := by dsimp [h]; omega
  have below : G≤h := by dsimp [h]; omega
  have scaled := Nat.mul_le_mul_left (k-1) below
  have parts : (k-1)*h+h=k*h := by rw [←Nat.succ_mul,show (k-1).succ=k by omega]
  change min a b≤w+k*h
  omega

open Finset Matrix UniversalCompletion
open MultiplicativeFoldProtocol (Solves side)

variable {X Y : Type*} [Fintype X] [Fintype Y]

def Row (ρ : Finset X→Finset Y→ℕ) (w k : ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ tag : X→Bool,let a := ρ (side P tag false) Q; let b := ρ (side P tag true) Q
    a<ρ P Q ∧ b<ρ P Q ∧ min a b≤w+k*(ρ P Q-max a b)

def Col (ρ : Finset X→Finset Y→ℕ) (w k : ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∃ tag : Y→Bool,let a := ρ P (side Q tag false); let b := ρ P (side Q tag true)
    a<ρ P Q ∧ b<ρ P Q ∧ min a b≤w+k*(ρ P Q-max a b)

theorem protocol (M : Matrix X Y ℤ) (ρ : Finset X→Finset Y→ℕ) (w k c d : ℕ) (hk : 0<k)
    (low : ∀ P Q,ρ P Q≤w+1 → Solves M P Q c)
    (high : ∀ P Q,w+1<ρ P Q → Solves M P Q c ∨ Row ρ w k P Q ∨ Col ρ w k P Q)
    (top : weight w (ρ univ univ)≤2^d) :
    ∃ p : Protocol X Y,p.cost≤4*(k*d+c)+1 ∧ ∀ x y,p.eval x y=M x y := by
  let μ (P : Finset X) (Q : Finset Y) := (weight w (ρ P Q))^k
  refine RankMassProtocol.protocol M μ c (k*d) (fun _ _ ↦ Nat.pow_pos (RankOverlapBudget.positive ..)) ?_ ?_
  · intro P Q
    by_cases small:ρ P Q≤w+1
    · exact Or.inl (low P Q small)
    have hard := Nat.lt_of_not_ge small
    rcases high P Q hard with done | row | col
    · exact Or.inl done
    · obtain ⟨tag,left,right,gap⟩ := row
      exact Or.inr (Or.inl ⟨tag,shifted w k _ _ _ hk hard left right gap⟩)
    · obtain ⟨tag,left,right,gap⟩ := col
      exact Or.inr (Or.inr ⟨tag,shifted w k _ _ _ hk hard left right gap⟩)
  · exact (Nat.pow_le_pow_left top k).trans_eq (by rw [←pow_mul,Nat.mul_comm])

end LogRank.RelativeRankBudget
