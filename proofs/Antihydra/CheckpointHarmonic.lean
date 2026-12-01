import proofs.Antihydra.CheckpointFrontier
import proofs.Antihydra.MahlerOptimal

namespace Antihydra.CheckpointHarmonic

open MahlerOptimal MahlerQuarter
open private terminal initial from proofs.Antihydra.MahlerOptimal
open private cs_bounds from proofs.Antihydra.MahlerOptimalBounds

/-- The three mantissas in each doubling interval. -/
def sampled (u : ℕ) : Prop :=
  ∃ k : ℕ, u=16*2^k ∨ u=20*2^k ∨ u=25*2^k

private theorem twice {u : ℕ} (h : sampled u) : sampled (2*u) := by
  obtain ⟨k,h|h|h⟩ := h
  · exact ⟨k+1,Or.inl (by rw [h,pow_succ]; ring)⟩
  · exact ⟨k+1,Or.inr (Or.inl (by rw [h,pow_succ]; ring))⟩
  · exact ⟨k+1,Or.inr (Or.inr (by rw [h,pow_succ]; ring))⟩

private theorem bracket (n : ℕ) (large : 16≤n) :
    ∃ p q, sampled p ∧ sampled q ∧ p≤n ∧ n<q ∧ 25*q≤32*p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n<32
    · have a : sampled 16 := ⟨0,Or.inl rfl⟩
      have b : sampled 20 := ⟨0,Or.inr (Or.inl rfl)⟩
      have c : sampled 25 := ⟨0,Or.inr (Or.inr rfl)⟩
      have d : sampled 32 := ⟨1,Or.inl rfl⟩
      by_cases na : n<20
      · exact ⟨16,20,a,b,large,na,by decide⟩
      by_cases nb : n<25
      · exact ⟨20,25,b,c,by omega,nb,by decide⟩
      · exact ⟨25,32,c,d,by omega,base,by decide⟩
    · obtain ⟨p,q,sp,sq,np,nq,ratio⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨2*p,2*q,twice sp,twice sq,by omega,by omega,by omega⟩

/-- A negative round forces a low density at one of its surrounding samples. -/
theorem density_witness {n : ℕ} (large : 16≤n) (negative : credit n 8<0) :
    ∃ u, sampled u ∧ 25*n<32*u ∧ 41*evens u<16*u := by
  obtain ⟨p,q,sp,sq,np,nq,ratio⟩ := bracket n large
  have f := CheckpointFrontier.frontier (T:=0) (W:=1) (by rfl) np nq.le
    (by simpa only [Nat.zero_add] using negative)
  simp [CheckpointFrontier.count,evens] at f
  by_cases thin : 41*evens p<16*p
  · exact ⟨p,sp,by omega,thin⟩
  · exact ⟨q,sq,by omega,by omega⟩

/-- The endpoint potential already proved for the actual seed gives a
strict first-harmonic threshold at a thin sampled prefix. -/
theorem harmonic_of_thin {u : ℕ} (thin : 41*evens u<16*u) :
    (1-16*penalty/41)*u-2.64 < MahlerSharp.total (13/10) u := by
  have eq : 41*(evens u:ℝ)<16*u := by exact_mod_cast thin
  have pos : 0<penalty := by unfold penalty; linarith only [cs_bounds.2.1]
  have mul := mul_pos pos (sub_pos.mpr eq)
  nlinarith only [attained u,terminal u,initial,mul]

private theorem rational_threshold {u : ℕ} (large : 4096≤u) (thin : 41*evens u<16*u) :
    (0.46:ℝ)*u < MahlerSharp.total (13/10) u := by
  have pr : penalty≤1.382 := by unfold penalty; linarith only [cs_bounds.1]
  have mul := mul_le_mul_of_nonneg_right pr (show (0:ℝ)≤u by positivity)
  have bound : (4096:ℝ)≤u := by exact_mod_cast large
  nlinarith only [harmonic_of_thin thin,mul,bound]

/-- A hypothetical halt forces a large first harmonic on a predetermined
three-point-per-doubling mesh. All finite seed inputs here are kernel-checked. -/
theorem witness (halt : ∃ n, haltedBy n 8) :
    ∃ u, sampled u ∧ 819200<u ∧ (0.46:ℝ)*u < MahlerSharp.total (13/10) u := by
  obtain ⟨_,n,_,bad⟩ := halt
  have late : 1048576<n := by
    by_contra! early
    exact SeedMillion.summary.1 ⟨n,early,bad⟩
  obtain ⟨u,s,near,thin⟩ := density_witness (by omega) bad
  exact ⟨u,s,by omega,rational_threshold (by omega) thin⟩

/-- Only the already replayed solvency horizon is external; there is no
finite harmonic assumption in the implication. -/
theorem beyond_billion (safe : ¬haltedBy 1610622366 8) (halt : ∃ n, haltedBy n 8) :
    ∃ u, sampled u ∧ 1073741824<u ∧ (0.46:ℝ)*u < MahlerSharp.total (13/10) u := by
  obtain ⟨_,n,_,bad⟩ := halt
  have late : 1610622366<n := by
    by_contra! early
    exact safe ⟨n,early,bad⟩
  obtain ⟨u,s,near,thin⟩ := density_witness (by omega) bad
  exact ⟨u,s,by omega,rational_threshold (by omega) thin⟩

#print axioms density_witness
#print axioms harmonic_of_thin
#print axioms witness
#print axioms beyond_billion

end Antihydra.CheckpointHarmonic
