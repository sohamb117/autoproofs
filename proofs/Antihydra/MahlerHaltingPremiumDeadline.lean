import proofs.Antihydra.MahlerHaltingPlateau

namespace Antihydra.MahlerHaltingPremiumDeadline

open MahlerOrbit MahlerQuarter HaltingResidual MahlerHaltingPlateau
open AcceleratedTerminalPlateau
open private credit_step from proofs.Antihydra.HaltingResidual
open private state state_add state_eq bit_state exit_bits from proofs.Antihydra.MahlerHaltingPlateau

/-- First ordinary time after the valuation-determined sequence of neutral triples. -/
def deadline (s : ℕ) := s+3*(plateauOrder s/3)+1

private theorem hit_deadline {n a : ℕ} (hc : credit n 8=a) (pos : 1≤a)
    (hit : evenBit n=1) (low : weight n*f n≤9/19+1/6) :
    credit (deadline (n+a+3)) 8 = -1 := by
  have w : (3/2:ℝ)≤weight n := by
    unfold weight
    calc (3/2:ℝ) = (3/2:ℝ)^(1:ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have next := even_step n hit
  unfold deficit at next
  have cross : weight (n+1)*f (n+1)≤9/19 := by linarith
  have cn : credit (n+1) 8=((a+2:ℕ):ℤ) := by
    rw [credit_step,if_pos hit,hc]; push_cast; rfl
  have bump : 0≤(4/513:ℝ)*(8/27:ℝ)^(plateauOrder ((n+1)+(a+2))/3) := by positivity
  have done := scaled_deadline cn (by linarith)
  change credit (deadline ((n+1)+(a+2))) 8 = -1 at done
  rwa [show n+1+(a+2)=n+a+3 by omega] at done

private theorem before_landing {t c : ℕ} (hc : credit t 8=c)
    (low : weight t*f t≤9/19+1/6) (except : credit (deadline (t+c+3)) 8≠-1) :
    credit (t+c) 8=0 ∧ f (t+c)=weight t*f t := by
  have go (j : ℕ) (le : j≤c) :
      credit (t+j) 8=(c:ℤ)-j ∧ deficit (t+j)=deficit t := by
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      obtain ⟨atc,eq⟩ := ih (by omega)
      have z : evenBit (t+j)=0 := by
        rcases bit_cases (t+j) with z|o
        · exact z
        · have cast : credit (t+j) 8=((c-j:ℕ):ℤ) := by omega
          have keep : weight (t+j)*f (t+j)≤9/19+1/6 := by unfold deficit at eq; linarith
          have done := hit_deadline cast (by omega) o keep
          rw [show (t+j)+(c-j)+3=t+c+3 by omega] at done
          exact (except done).elim
      rw [Nat.add_succ,credit_step,z,if_neg (by decide : ¬(0:ℕ)=1),odd_step _ z,eq]
      push_cast
      exact ⟨by omega,rfl⟩
  obtain ⟨a,b⟩ := go c le_rfl
  have zero : credit (t+c) 8=0 := by omega
  have wt : weight (t+c)=1 := by simp [weight,zero]
  unfold deficit at b
  rw [wt,one_mul] at b
  exact ⟨zero,by linarith⟩

private theorem exit_deadlines {u : ℕ} (zero : credit u 8=0)
    (low : f (u+3*(plateauOrder u/3))≤9/19+4/81) :
    credit (deadline u) 8 = -1 ∨ credit (deadline (u+3*(plateauOrder u/3)+6)) 8 = -1 := by
  let v := u+3*(plateauOrder u/3)
  have c0 : credit v 8=0 := ((run_identity u _ le_rfl).1).trans zero
  change f v≤9/19+4/81 at low
  by_cases rem : plateauOrder u%3=0
  · left
    have eq : order (state u)=plateauOrder u := by rw [state_eq]; rfl
    have out := (exit_even_iff (state u)).mpr (by simpa only [eq] using rem)
    rw [eq,←state_add,←bit_state] at out
    change evenBit v=0 at out
    change credit (v+1) 8 = -1
    rw [credit_step,out,c0]; decide
  · right
    obtain ⟨one,two⟩ := exit_bits rem
    change evenBit v=1 at one
    change evenBit (v+1)=1 ∨ evenBit (v+2)=1 at two
    change credit (deadline (v+6)) 8 = -1
    have c1 : credit (v+1) 8=2 := by rw [credit_step,if_pos one,c0]; decide
    have w0 : weight v=1 := by simp [weight,c0]
    have next := even_step v one
    unfold deficit at next
    rw [w0] at next
    have low1 : weight (v+1)*f (v+1)≤9/19+1/6 := by linarith
    rcases bit_cases (v+1) with z|o
    · have yes : evenBit (v+2)=1 := by omega
      have c2 : credit (v+2) 8=1 := by
        rw [show v+2=v+1+1 by omega,credit_step,z,c1]; decide
      have keep := odd_step (v+1) z
      unfold deficit at keep
      have low2 : weight (v+2)*f (v+2)≤9/19+1/6 := by linarith
      exact hit_deadline (a:=1) c2 (by decide) yes low2
    · exact hit_deadline (a:=2) c1 (by decide) o low1

/-- At the amplified threshold, the arithmetic of the starting state gives
    three explicit candidate rounds, one of which has credit exactly minus one. -/
theorem amplified_deadlines {t c : ℕ} (hc : credit t 8=c)
    (low : weight t*f t≤9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)) :
    let u := t+c
    let v := u+3*(plateauOrder u/3)
    credit (deadline u) 8 = -1 ∨ credit (deadline (u+3)) 8 = -1 ∨
      credit (deadline (v+6)) 8 = -1 := by
  let u := t+c
  let k := plateauOrder u/3
  change credit (deadline u) 8 = -1 ∨ credit (deadline (u+3)) 8 = -1 ∨
    credit (deadline (u+3*k+6)) 8 = -1
  by_cases h : credit (deadline (u+3)) 8 = -1
  · exact Or.inr (Or.inl h)
  have up : (8/27:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  change weight t*f t≤9/19+(4/81:ℝ)*(8/27:ℝ)^k at low
  obtain ⟨zero,land⟩ := before_landing hc (by linarith) h
  change f u=weight t*f t at land
  have eq := (run_identity u k le_rfl).2
  have pos : 0<(8/27:ℝ)^k := by positivity
  have terminal : f (u+3*k)≤9/19+4/81 := by
    by_contra! bad
    have scaled := mul_lt_mul_of_pos_left (show (4/81:ℝ)<f (u+3*k)-9/19 by linarith) pos
    linarith
  rcases exit_deadlines (u:=u) zero terminal with first|third
  · exact Or.inl first
  · exact Or.inr (Or.inr third)

#print axioms amplified_deadlines

end Antihydra.MahlerHaltingPremiumDeadline
