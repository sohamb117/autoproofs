import proofs.Antihydra.GenerationExtinction
import proofs.Antihydra.SeedMillion

namespace Antihydra.CheckpointFrontier

open MahlerQuarter
open private even_mono from proofs.Antihydra.GenerationExtinction

/-- The number of even heights in the next u rounds from a fixed origin T. -/
def count (T u : ℕ) := evens (T+u)-evens T

private theorem count_eq (T u : ℕ) : count T u+evens T=evens (T+u) :=
  Nat.sub_add_cancel (even_mono (by omega))

private theorem smooth (a d : ℕ) : evens (a+d)≤evens a+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,evens_step]
    rcases bit_cases (a+d) with h|h <;> omega

/-- Counts at both ends constrain the worst internal credit, including
possible recovery after the first failure. -/
theorem frontier {T W p q L : ℕ} (bank : 3*evens T+1=T+W)
    (left : p≤L) (right : L≤q) (negative : credit (T+L) 8<0) :
    2*count T p+count T q+W≤q := by
  have early := even_mono (show T+p≤T+L by omega)
  have late := smooth (T+L) (q-L)
  rw [show T+L+(q-L)=T+q by omega] at late
  rw [credit_eq_evens] at negative
  have cp := count_eq T p
  have cq := count_eq T q
  omega

/-- At a first failure the endpoint slack counts twice the premature evens
and once the late odds relative to an odd-then-even template. -/
theorem slack {T W p q L : ℕ} (bank : 3*evens T+1=T+W)
    (left : p≤L) (right : L≤q) (negative : credit (T+L) 8= -1) :
    q-(W+2*count T p+count T q) =
      2*(count T L-count T p)+(q-L-(count T q-count T L)) := by
  have early := even_mono (show T+p≤T+L by omega)
  have later := even_mono (show T+L≤T+q by omega)
  have late := smooth (T+L) (q-L)
  rw [show T+L+(q-L)=T+q by omega] at late
  rw [credit_eq_evens] at negative
  have cp := count_eq T p
  have cl := count_eq T L
  have cq := count_eq T q
  omega

/-- Each remaining candidate split is determined by the number of evens
before it. The measured slack gives a finite bound on that number. -/
theorem split_candidates {T W p q L : ℕ} (bank : 3*evens T+1=T+W)
    (left : p≤L) (right : L≤q) (negative : credit (T+L) 8= -1) :
    ∃ i, L=W+3*count T p+3*i ∧ 2*i ≤ q-(W+2*count T p+count T q) := by
  have sum := slack bank left right negative
  have early := even_mono (show T+p≤T+L by omega)
  have cl := count_eq T L
  have cp := count_eq T p
  rw [credit_eq_evens] at negative
  exact ⟨count T L-count T p,by omega,by omega⟩

/-- Fixed sample offsets, with two distinct samples per doubling. -/
def sampled (u : ℕ) : Prop := ∃ k : ℕ, u=2^k ∨ u=3*2^k

private theorem twice {u : ℕ} (h : sampled u) : sampled (2*u) := by
  obtain ⟨k,h|h⟩ := h
  · exact ⟨k+1,Or.inl (by rw [h,pow_succ]; omega)⟩
  · refine ⟨k+1,Or.inr ?_⟩
    rw [h,pow_succ]
    ring

private theorem bracket (n : ℕ) (large : 2≤n) :
    ∃ p q, sampled p ∧ sampled q ∧ p≤n ∧ n<q ∧ 2*q≤3*p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases base : n<4
    · rcases (show n=2 ∨ n=3 by omega) with rfl|rfl
      · exact ⟨2,3,⟨1,Or.inl rfl⟩,⟨0,Or.inr rfl⟩,by decide,by decide,by decide⟩
      · exact ⟨3,4,⟨0,Or.inr rfl⟩,⟨2,Or.inl rfl⟩,by decide,by decide,by decide⟩
    · obtain ⟨p,q,sp,sq,lp,rq,ratio⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨2*p,2*q,twice sp,twice sq,by omega,by omega,by omega⟩

/-- A negative round forces an absolute deficit at one of the two surrounding
sample times on the fixed mesh. The right sample can follow the negative round. -/
theorem sparse_deficit {T W L : ℕ} (bank : 3*evens T+1=T+W) (positive : 0<W)
    (negative : credit (T+L) 8<0) :
    ∃ u, sampled u ∧ 21*count T u+7*W≤9*u := by
  by_cases small : L<2
  · have zero := count_eq T L
    have mono := even_mono (show T≤T+L by omega)
    rw [credit_eq_evens] at negative
    have one : L=1 := by omega
    exact ⟨L,⟨0,Or.inl (by omega)⟩,by omega⟩
  · obtain ⟨p,q,sp,sq,left,right,ratio⟩ := bracket L (by omega)
    have h := frontier bank left right.le negative
    by_cases first : 21*count T p+7*W≤9*p
    · exact ⟨p,sp,first⟩
    · exact ⟨q,sq,by omega⟩

theorem sparse_square {T W L : ℕ} (bank : 3*evens T+1=T+W) (positive : 0<W)
    (negative : credit (T+L) 8<0) :
    ∃ u, sampled u ∧ 21*count T u+7*W≤9*u ∧
      8*W*u ≤ 21*(u-2*count T u)^2 := by
  obtain ⟨u,s,thin⟩ := sparse_deficit bank positive negative
  refine ⟨u,s,thin,?_⟩
  let m := count T u
  let d := u-2*m
  have basic : 3*u+14*W ≤ 21*d := by dsimp [d,m]; omega
  have sq := Nat.mul_self_le_mul_self basic
  have am : (0:ℤ) ≤ ((3*u:ℤ)-14*W)^2 := sq_nonneg _
  have sq' : ((3*u+14*W:ℕ):ℤ)^2 ≤ ((21*d:ℕ):ℤ)^2 := by exact_mod_cast (by simpa [pow_two] using sq : (3*u+14*W)^2≤(21*d)^2)
  change 8*W*u≤21*d^2
  zify
  push_cast at sq'
  nlinarith

private theorem restart {T W : ℕ} (safe : ¬haltedBy T 8) (bank : 3*evens T+1=T+W)
    (positive : 0<W) (halt : ∃ n, haltedBy n 8) :
    ∃ u, sampled u ∧ 21*count T u+7*W≤9*u ∧
      8*W*u ≤ 21*(u-2*count T u)^2 := by
  obtain ⟨_,n,_,bad⟩ := halt
  have late : T<n := by
    by_contra! le
    exact safe ⟨n,le,bad⟩
  exact sparse_square (L:=n-T) bank positive (by simpa [show T+(n-T)=n by omega] using bad)

/-- The finite input at 2^20 is checked inside Lean. -/
theorem million (halt : ∃ n, haltedBy n 8) :
    ∃ u, sampled u ∧ 21*count 1048576 u+7*522585≤9*u ∧
      8*522585*u≤21*(u-2*count 1048576 u)^2 := by
  have bank := SeedMillion.summary.2
  rw [credit_eq_evens] at bank
  exact restart SeedMillion.summary.1 (by omega) (by decide) halt

/-- The finite input at 2^30 is supplied by the published integer replay. -/
theorem billion (safe : ¬haltedBy 1073741824 8) (creditAt : credit 1073741824 8=536880530)
    (halt : ∃ n, haltedBy n 8) :
    ∃ u, sampled u ∧ 21*count 1073741824 u+7*536880531≤9*u ∧
      8*536880531*u≤21*(u-2*count 1073741824 u)^2 := by
  rw [credit_eq_evens] at creditAt
  exact restart safe (by omega) (by decide) halt

#print axioms frontier
#print axioms slack
#print axioms split_candidates
#print axioms sparse_deficit
#print axioms sparse_square
#print axioms million
#print axioms billion

end Antihydra.CheckpointFrontier
