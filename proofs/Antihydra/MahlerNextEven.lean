import proofs.Antihydra.HaltingResidual

namespace Antihydra.MahlerNextEven

open MahlerOrbit MahlerQuarter HaltingResidual
open private height_floor from proofs.Antihydra.Proof
open private credit_step from proofs.Antihydra.HaltingResidual

/-- Number of consecutive odd heights starting at the given seed-eight time. -/
def gap (t : ℕ) := padicValNat 2 (height t 8-1)

/-- Time of the first even height at or after t. -/
def nextEven (t : ℕ) := t+gap t

private theorem gap_spec (t : ℕ) :
    p (t+gap t)=0 ∧ ∀ j<gap t, p (t+j)=1 := by
  classical
  let ex : ∃ j, p (t+j)=0 := (both_parities t).1
  let r := Nat.find ex
  have hit : p (t+r)=0 := Nat.find_spec ex
  have pre (j : ℕ) (lt : j<r) : p (t+j)=1 := by
    have absent := Nat.find_min ex lt
    unfold p at absent ⊢
    omega
  have sc := odd_block_scale t r pre
  have endmod : height (t+r) 8%2=0 := hit
  have pos_end := (height_floor (t+r)).1
  have pos_start := (height_floor t).1
  have odd_end : ¬2∣height (t+r) 8-1 := by omega
  have odd_pow : ¬2∣3^r := by
    have h : (3:ℕ)^r%2=1 := by simp [Nat.pow_mod]
    omega
  have ord := congrArg (padicValNat 2) sc
  rw [padicValNat.mul (by positivity) (by omega : height (t+r) 8-1≠0),
    padicValNat.mul (by positivity) (by omega : height t 8-1≠0),
    padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd odd_end,
    padicValNat.eq_zero_of_not_dvd odd_pow,Nat.add_zero,Nat.zero_add] at ord
  change r=gap t at ord
  rw [←ord]
  exact ⟨hit,pre⟩

/-- The arithmetic endpoint really is an even height. -/
theorem next_hit (t : ℕ) : evenBit (nextEven t)=1 := by
  simp only [nextEven,evenBit,(gap_spec t).1,Nat.sub_zero]

/-- Every digit strictly before the endpoint, starting at t, is zero. -/
theorem before_next {t j : ℕ} (lt : j<gap t) : evenBit (t+j)=0 := by
  simp only [evenBit,(gap_spec t).2 j lt,Nat.sub_self]

private theorem block (t j : ℕ) (le : j≤gap t) :
    credit (t+j) 8=credit t 8-(j:ℤ) ∧ deficit (t+j)=deficit t := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨c,q⟩ := ih (by omega)
    have z := before_next (t:=t) (j:=j) (by omega)
    rw [Nat.add_succ,credit_step,z,if_neg (by decide : ¬(0:ℕ)=1),odd_step _ z,c,q]
    push_cast
    exact ⟨by omega,rfl⟩

/-- Credit has decreased by precisely the number of intervening odd heights. -/
theorem credit_next (t : ℕ) : credit (nextEven t) 8=credit t 8-(gap t:ℤ) :=
  (block t (gap t) le_rfl).1

/-- The scaled Mahler residual is invariant until the next even height. -/
theorem residual_next (t : ℕ) :
    weight (nextEven t)*f (nextEven t)=weight t*f t := by
  have eq := (block t (gap t) le_rfl).2
  change 9/19-weight (nextEven t)*f (nextEven t)=9/19-weight t*f t at eq
  linarith

#print axioms next_hit
#print axioms before_next
#print axioms credit_next
#print axioms residual_next

end Antihydra.MahlerNextEven
