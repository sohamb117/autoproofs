import proofs.Antihydra.CheckpointHarmonic

namespace Antihydra.CheckpointSwitches

open Finset MahlerOptimal MahlerQuarter MahlerQuadratic
open private terminal initial from proofs.Antihydra.MahlerOptimal
open private cs_bounds from proofs.Antihydra.MahlerOptimalBounds
open private even_mono from proofs.Antihydra.GenerationExtinction

private theorem switch_counts (a d : ℕ) :
    switches (a+d)+evenBit a+2*evens a ≤ switches a+2*evens (a+d)+evenBit (a+d) ∧
    switches (a+d)+evenBit (a+d)+2*evens (a+d) ≤ switches a+2*d+evenBit a+2*evens a := by
  induction d with
  | zero => simp; omega
  | succ d ih =>
    rw [Nat.add_succ,show switches (a+d+1)=switches (a+d)+switchBit (a+d) from sum_range_succ _ _,evens_step]
    rcases bit_cases (a+d) with h|h <;> rcases bit_cases (a+d+1) with j|j <;>
      simp [switchBit,h,j] at ih ⊢ <;> omega

/-- The true switch count constrains how closely a block can resemble
the failure-minimizing sequence of all odd heights followed by all evens. -/
theorem switch_frontier {p n q : ℕ} (left : p≤n) (right : n≤q) (bad : credit n 8<0) :
    switches q +4*evens p+2*evens q≤switches p+2*q := by
  have early := (switch_counts p (n-p)).1
  rw [show p+(n-p)=n by omega] at early
  have late := (switch_counts n (q-n)).2
  rw [show n+(q-n)=q by omega] at late
  have mon := even_mono left
  have bound : evenBit n≤1 := by rcases bit_cases n with h|h <;> omega
  rw [credit_eq_evens] at bad
  omega

private theorem count_of_harmonic {u : ℕ} (large : 32768≤u)
    (low : MahlerSharp.total (13/10) u≤(0.46:ℝ)*u) : 25*u≤64*evens u := by
  have upper : penalty≤1.382 := by unfold penalty; linarith only [cs_bounds.1]
  have mul := mul_le_mul_of_nonneg_right upper (show (0:ℝ)≤evens u by positivity)
  have ur : (32768:ℝ)≤u := by exact_mod_cast large
  exact_mod_cast (show 25*(u:ℝ)≤64*evens u by nlinarith only [attained u,terminal u,initial,low,mul,ur])

/-- A negative credit between two harmonic samples no more than 10/7
apart forces the switch rate down to at most five twelfths. -/
theorem thin_switches {p n q : ℕ} (large : 32768≤p) (left : p≤n) (right : n≤q)
    (ratio : 7*q≤10*p) (bad : credit n 8<0) (lp : MahlerSharp.total (13/10) p≤(0.46:ℝ)*p)
    (lq : MahlerSharp.total (13/10) q≤(0.46:ℝ)*q) :
    12*(switches q-switches p) ≤ 5*(q-p) := by
  have cp := count_of_harmonic large lp
  have cq := count_of_harmonic (by omega) lq
  have sf := switch_frontier left right bad
  omega

/-- Two adjacent endpoints of one of the two intervals per doubling. -/
def adjacent (p q : ℕ) : Prop := ∃ k : ℕ,
  (p=7*2^k ∧ q=10*2^k) ∨ (p=10*2^k ∧ q=14*2^k)

private theorem twice {p q : ℕ} (h : adjacent p q) : adjacent (2*p) (2*q) := by
  obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨k+1, Or.inl ⟨by rw [pow_succ];ring,by rw [pow_succ];ring⟩⟩
  · exact ⟨k+1, Or.inr ⟨by rw [pow_succ];ring,by rw [pow_succ];ring⟩⟩

private theorem bracket (n : ℕ) (large : 7≤n) :
    ∃ p q, adjacent p q ∧ p≤n ∧ n<q ∧ 7*q≤10*p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n<14
    · by_cases first : n<10
      · exact ⟨7,10,⟨0,Or.inl ⟨rfl,rfl⟩⟩,large,first,by decide⟩
      · exact ⟨10,14,⟨0,Or.inr ⟨rfl,rfl⟩⟩,by omega,base,by decide⟩
    · obtain ⟨p,q,adj,lp,rq,ratio⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨2*p,2*q,twice adj,by omega,by omega,by omega⟩

theorem witness (halt : ∃ n, haltedBy n 8) :
    ∃ p q, adjacent p q ∧ 734003<p ∧
      ((0.46:ℝ)*p<MahlerSharp.total (13/10) p ∨
       (0.46:ℝ)*q<MahlerSharp.total (13/10) q ∨ 12*(switches q-switches p)≤5*(q-p)) := by
  obtain ⟨_,n,_,bad⟩ := halt
  have late : 1048576<n := by
    by_contra! early
    exact SeedMillion.summary.1 ⟨n,early,bad⟩
  obtain ⟨p,q,adj,left,right,ratio⟩ := bracket n (by omega)
  refine ⟨p,q,adj,by omega,?_⟩
  by_cases hp : (0.46:ℝ)*p<MahlerSharp.total (13/10) p
  · exact Or.inl hp
  by_cases hq : (0.46:ℝ)*q<MahlerSharp.total (13/10) q
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (thin_switches (by omega) left right.le ratio bad (le_of_not_gt hp) (le_of_not_gt hq)))

#print axioms switch_frontier
#print axioms thin_switches
#print axioms witness

end Antihydra.CheckpointSwitches
