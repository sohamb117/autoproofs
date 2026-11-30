import proofs.Antihydra.AcceleratedCredit

namespace Antihydra.AcceleratedPair

open AcceleratedOrbit AcceleratedReturn AcceleratedCredit

set_option maxRecDepth 10000
set_option exponentiation.threshold 5000

/-- The distance-one, (2,3)-prime specialization of Bennett--Filaseta--Trifonov,
    J. reine angew. Math. 629 (2009), Theorem 2.1. The listed exceptional pairs
    all differ by at least two. The exponent 0.285 is written as 57/200. -/
def ConsecutiveCofactorBound : Prop :=
  ∀ a b q r : ℕ, 2^b*r = 3^a*q+1 → 1000 < 2^b*r →
    (3^a*q)^57 ≤ (max q r)^200

/-- An upper bound for the incoming value, in integral powers. -/
theorem upper_band (k : ℕ) :
    (3*oddValue k+1)^200 ≤ 2^(1000+117*elapsed k) := by
  let T := elapsed k
  have band := (return_band k).2
  change 2^T*oddValue k < 8*3^T at band
  have comp := Nat.pow_le_pow_left (by decide : 2≤3) T
  have up : 2^T*(3*oddValue k+1) ≤ 32*3^T := by
    rw [show 2^T*(3*oddValue k+1)=3*(2^T*oddValue k)+2^T by ring]; omega
  have h := Nat.pow_le_pow_left up 200
  rw [mul_pow,mul_pow] at h
  have mul3 := Nat.pow_le_pow_left (by decide : (3:ℕ)^200≤2^317) T
  rw [←pow_mul,←pow_mul,Nat.mul_comm 200 T] at mul3
  apply Nat.le_of_mul_le_mul_left (c:=2^(T*200)) _ (by positivity)
  calc 2^(T*200)*(3*oddValue k+1)^200 = (2^T)^200*(3*oddValue k+1)^200 := by rw [pow_mul]
       _ ≤ 32^200*(3^T)^200 := h
       _ ≤ 2^1000*2^(317*T) := by
         rw [←pow_mul]
         exact Nat.mul_le_mul (by decide) mul3
       _ = 2^(T*200)*2^(1000+117*T) := by rw [←pow_add,←pow_add]; congr 1; omega

/-- A matching lower estimate from 3^12 > 2^19. -/
theorem lower_band (k : ℕ) :
    2^(7*elapsed k) ≤ (3*oddValue k)^12 := by
  let T := elapsed k
  have band := (return_band k).1
  change 7*3^T ≤ 2^T*oddValue k at band
  have low : 3^T ≤ 2^T*(3*oddValue k) := by
    rw [show 2^T*(3*oddValue k)=3*(2^T*oddValue k) by ring]; omega
  have raised := Nat.pow_le_pow_left low 12
  rw [mul_pow] at raised
  have comp := Nat.pow_le_pow_left (by decide : (2:ℕ)^19≤3^12) T
  rw [←pow_mul,←pow_mul,Nat.mul_comm 12 T] at comp
  apply Nat.le_of_mul_le_mul_left (c:=2^(T*12)) _ (by positivity)
  calc 2^(T*12)*2^(7*T) = 2^(19*T) := by rw [←pow_add]; congr 1; omega
       _ ≤ 3^(T*12) := comp
       _ ≤ 2^(T*12)*(3*oddValue k)^12 := by simpa only [←pow_mul] using raised

private theorem factor_cost {g T z q : ℕ} (fac : 2^g*q=z) (positive : 0<q)
    (upper : z^200 ≤ 2^(1000+117*T)) : 200*g ≤ 1000+117*T := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  have small : 2^g ≤ z := by rw [←fac]; exact Nat.le_mul_of_pos_right _ positive
  exact (show 2^(200*g) ≤ z^200 by
    simpa only [←pow_mul,Nat.mul_comm g 200] using Nat.pow_le_pow_left small 200).trans upper

private theorem cofactor_cost {g T N z q : ℕ} (fac : 2^g*q=z)
    (upper : z^200 ≤ 2^(1000+117*T)) (large : 2^(399*N) ≤ q^2400) :
    2400*g+399*N ≤ 12000+1404*T := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc 2^(2400*g+399*N) = (2^g)^2400*2^(399*N) := by rw [pow_add,←pow_mul,Nat.mul_comm g 2400]
       _ ≤ (2^g)^2400*q^2400 := Nat.mul_le_mul_left _ large
       _ = (z^200)^12 := by rw [←mul_pow,fac,←pow_mul]
       _ ≤ (2^(1000+117*T))^12 := Nat.pow_le_pow_left upper 12
       _ = 2^(12000+1404*T) := by rw [←pow_mul]; congr 1; omega

/-- The sum of two consecutive actual return times is bounded at every index,
    with an explicit additive constant and a stated external theorem. -/
theorem adjacent_repayment (B : ConsecutiveCofactorBound) (k : ℕ) :
    4*elapsed (k+2) ≤ 9*elapsed k+60 ∧
      (25*(elapsed (k+1)+20) ≤ 34*(elapsed k+20) ∨
       50*(elapsed (k+2)+20) ≤ 71*(elapsed (k+1)+20)) := by
  let a := gap k
  let b := gap (k+1)
  let q := oddPart (oddValue k)
  let r := oddPart (oddValue (k+1))
  let T := elapsed k
  let S := elapsed (k+1)
  let x := 3*oddValue k+1
  let z := 3*oddValue (k+1)+1
  have eqQ : 2^a*q=x := (factor (oddValue k)).symm
  have eqR : 2^b*r=z := (factor (oddValue (k+1))).symm
  have posA : 0<a := gap_pos k
  have eq3 : 3^a*q=3*oddValue (k+1) := by
    change 3^a*q=3*(3^(a-1)*q)
    conv_lhs => rw [show a=a-1+1 by omega,pow_succ]
    ring
  have neighbors : 2^b*r=3^a*q+1 := by rw [eqR,eq3]
  have hS : S=T+a := elapsed_succ k
  have hT : elapsed (k+2)=S+b := elapsed_succ (k+1)
  have goodQ := oddPart_pos (oddValue k)
  have goodR := oddPart_pos (oddValue (k+1))
  change 0<q at goodQ
  change 0<r at goodR
  have ua := upper_band k
  have ub := upper_band (k+1)
  change x^200 ≤ 2^(1000+117*T) at ua
  change z^200 ≤ 2^(1000+117*S) at ub
  have ca := factor_cost eqQ goodQ ua
  have cb := factor_cost eqR goodR ub
  by_cases small : z≤1000
  · have pa : 3^a≤1000 := by
      have := Nat.le_mul_of_pos_right (3^a) goodQ
      rw [←eqR,neighbors] at small
      omega
    have pb : 2^b≤1000 := (Nat.le_mul_of_pos_right _ goodR).trans (eqR ▸ small)
    have ha : a<7 := by
      by_contra! hh
      have cmp := Nat.pow_le_pow_right (by decide : 0<3) hh
      omega
    have hb : b<10 := by
      by_contra! hh
      have cmp := Nat.pow_le_pow_right (by decide : 0<2) hh
      omega
    omega
  · have big := B a b q r neighbors (by omega)
    rw [eq3] at big
    have low := lower_band (k+1)
    have p₁ := Nat.pow_le_pow_left low 57
    have p₂ := Nat.pow_le_pow_left big 12
    rw [←pow_mul,←pow_mul] at p₁ p₂
    have power := p₁.trans p₂
    have hg : 2^(399*S) ≤ (max q r)^2400 := by
      change 2^(7*S*57) ≤ (max q r)^2400 at power
      rwa [show 7*S*57=399*S by omega] at power
    by_cases larger : r≤q
    · rw [Nat.max_eq_left larger] at hg
      have joint := cofactor_cost eqQ ua hg
      omega
    · rw [Nat.max_eq_right (by omega : q≤r)] at hg
      have joint := cofactor_cost eqR ub hg
      omega

theorem single_growth (k : ℕ) :
    200*(elapsed (k+1)+20) ≤ 317*(elapsed k+20) := by
  have h := factor_cost (factor (oddValue k)).symm (oddPart_pos _) (upper_band k)
  change 200*gap k ≤ 1000+117*elapsed k at h
  rw [elapsed_succ]
  omega

/-- Every expensive return can be paired with its cheap predecessor. -/
theorem one_or_two (B : ConsecutiveCofactorBound) (k : ℕ) :
    100*(elapsed (k+2)+20) ≤ 147*(elapsed (k+1)+20) ∨
      100^2*(elapsed (k+2)+20) ≤ 147^2*(elapsed k+20) := by
  have step := single_growth (k+1)
  change 200*(elapsed (k+2)+20) ≤ 317*(elapsed (k+1)+20) at step
  obtain cheap | regular := (adjacent_repayment B k).2
  · right; omega
  · left; omega

private theorem geometric_induction (f : ℕ → ℕ) (C : ℕ) (base : f 0≤C)
    (first : 100*f 1≤147*C)
    (step : ∀ j, 100*f (j+2)≤147*f (j+1) ∨ 100^2*f (j+2)≤147^2*f j)
    (n : ℕ) : 100^n*f n ≤ 147^n*C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using base
    | succ j =>
      cases j with
      | zero => simpa using first
      | succ j =>
        obtain normal | pair := step j
        · have prev := ih (j+1) (by omega)
          calc 100^(j+2)*f (j+2) = 100^(j+1)*(100*f (j+2)) := by ring
               _ ≤ 100^(j+1)*(147*f (j+1)) := Nat.mul_le_mul_left _ normal
               _ = 147*(100^(j+1)*f (j+1)) := by ring
               _ ≤ 147*(147^(j+1)*C) := Nat.mul_le_mul_left _ prev
               _ = _ := by ring
        · have prev := ih j (by omega)
          calc 100^(j+2)*f (j+2) = 100^j*(100^2*f (j+2)) := by ring
               _ ≤ 100^j*(147^2*f j) := Nat.mul_le_mul_left _ pair
               _ = 147^2*(100^j*f j) := by ring
               _ ≤ 147^2*(147^j*C) := Nat.mul_le_mul_left _ prev
               _ = _ := by ring

private theorem elapsed_one : elapsed 1=1 := by
  have record := (AcceleratedRepeats.follows_encode [0] 7 (by decide)).mp
    ((AcceleratedRepeats.follows_iff_dvd _ 7 (by decide)).mpr (by decide))
  exact elapsed_record [0] 0 record

/-- Effective count from the seed, with no unknown onset or multiplicative
    constant after applying the stated factorization theorem. -/
theorem seed_geometric (B : ConsecutiveCofactorBound) (k : ℕ) :
    100^k*(elapsed k+20) ≤ 147^k*20 := by
  apply geometric_induction (fun n => elapsed n+20) 20 (by decide)
  · rw [elapsed_one]; decide
  · exact one_or_two B

/-- Start at any actual return, losing only the stated 11/10 factor for
    the first step, which has no predecessor inside this interval. -/
theorem checkpoint_geometric (B : ConsecutiveCofactorBound) (k n : ℕ) :
    100^n*(10*(elapsed (k+n)+20)) ≤ 147^n*(11*(elapsed k+20)) := by
  apply geometric_induction (fun j => 10*(elapsed (k+j)+20)) (11*(elapsed k+20))
  · simp
  · have := single_growth k; omega
  · intro j
    have h := one_or_two B (k+j)
    simp only [Nat.add_assoc] at h
    omega

theorem seed_count (B : ConsecutiveCofactorBound) {k N : ℕ}
    (time : 147^k*20 ≤ 100^k*(N+20)) : k ≤ evens N := by
  have h := (seed_geometric B k).trans time
  have pos : 0<(100:ℕ)^k := by positivity
  have le : elapsed k ≤ N := by have := Nat.le_of_mul_le_mul_left h pos; omega
  have monotone : Monotone evens := monotone_nat_of_le_succ fun n => by rw [evens]; omega
  simpa only [evens_at_return] using monotone le

/-- An abstract increasing return-time sequence satisfying the regular-step
    bound can still exceed three steps per return. -/
private def model : ℕ → ℕ
  | 0 => 0
  | n+1 => 4*model n/3+1

theorem regular_growth_allows_crossing :
    ∃ f : ℕ → ℕ, f 0=0 ∧ f 1=1 ∧ (∀ n, f n < f (n+1) ∧
        50*(f (n+1)+20) ≤ 71*(f n+20)) ∧ 3*10 < f 10 := by
  refine ⟨model,rfl,rfl,?_,by decide⟩
  intro n
  rw [model]
  omega

#print axioms adjacent_repayment
#print axioms seed_geometric
#print axioms checkpoint_geometric
#print axioms seed_count

end Antihydra.AcceleratedPair
