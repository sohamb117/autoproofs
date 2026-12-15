import proofs.Antihydra.MahlerFirstFailureGraph

namespace Antihydra.MahlerFirstFailure

open Finset MahlerHarmonic MahlerOptimalWord MahlerQuarter

/-- The vertex prices telescope for every overlapping sequence of eleven-bit words. -/
theorem overlap_cap (w : ℕ → ℕ) (hw : ∀ n, w n<2048)
    (overlap : ∀ n, w n/2=w (n+1)%1024) (N : ℕ) :
    2*(∑i ∈ range N, score (w i))+944*(∑i ∈ range N, (↑(w i%2):ℤ))+
      4317*(∑i ∈ range N, (sw (w i):ℤ))+price (w N%1024) ≤
      20946*(N:ℤ)+price (w 0%1024) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e := edge_spec (hw n)
    unfold edge at e
    rw [overlap n] at e
    simp only [sum_range_succ,Nat.cast_succ]
    omega

/-- All earlier prefix-credit restrictions can be retained in this relaxation;
    its endpoint condition alone gives the upper half of the exact optimal slope. -/
theorem failure_cap (w : ℕ → ℕ) (hw : ∀ n, w n<2048)
    (overlap : ∀ n, w n/2=w (n+1)%1024) (N : ℕ)
    (endpoint : (N:ℤ)=3*(∑i ∈ range N, (↑(w i%2):ℤ))+1) :
    6*(∑i ∈ range N, score (w i))+12951*(∑i ∈ range N, (sw (w i):ℤ)) ≤
      61894*(N:ℤ)+189563 := by
  have h := overlap_cap w hw overlap N
  have u := price_cap ⟨w 0%1024,by omega⟩
  have l := price_nonneg (w N%1024)
  change price (w 0%1024)≤62873 at u
  omega

private theorem seed_digit (n : ℕ) :
    word 11 n%2=evenBit n ∧ sw (word 11 n)=MahlerQuadratic.switchBit n := by
  have a := word_halves 10 n
  have b := word_halves 9 (n+1)
  exact ⟨a.1,by simp only [sw,MahlerQuadratic.switchBit,a.1,a.2,b.1]⟩

/-- Seed eight starts at vertex 375, whose price is zero. -/
theorem seed_score_cap (N : ℕ) :
    2*(∑i ∈ range N, score (word 11 i))+944*(evens N:ℤ)+
      4317*(MahlerQuadratic.switches N:ℤ) ≤ 20946*(N:ℤ) := by
  have overlap (n : ℕ) : word 11 n/2=word 11 (n+1)%1024 :=
    (word_halves 10 n).2.trans (word_mod 10 (n+1)).symm
  have cnt : (∑i ∈ range N, (evenBit i:ℤ))=evens N := by
    induction N with
    | zero => simp [evens]
    | succ n ih => rw [sum_range_succ,ih,evens_step,Nat.cast_add]
  have swsum : (∑i ∈ range N, (MahlerQuadratic.switchBit i:ℤ))=MahlerQuadratic.switches N := by
    simp [MahlerQuadratic.switches]
  have h := overlap_cap (word 11) (word_lt 11) overlap N
  have start : price (word 11 0%1024)=0 := by decide +kernel
  simp only [(seed_digit _).1,(seed_digit _).2,cnt,swsum,start,add_zero] at h
  have l := price_nonneg (word 11 N%1024)
  omega

theorem seed_failure_cap {N : ℕ} (fail : N=3*evens N+1) :
    6*(∑i ∈ range N, score (word 11 i))+12951*(MahlerQuadratic.switches N:ℤ)
      ≤ 61894*(N:ℤ)+944 := by
  have h := seed_score_cap N
  omega

/-- For the true first harmonic the division-free form is convenient. -/
theorem seed_failure_harmonic {N : ℕ} (fail : N=3*evens N+1) :
    60000*MahlerSharp.total (13/10) N+12951*(MahlerQuadratic.switches N:ℝ)
      ≤ 61894*(N:ℝ)+944 := by
  have h := Int.cast_le (R:=ℝ).mpr (seed_failure_cap fail)
  push_cast at h
  have g := score_bound N
  push_cast at g
  linarith only [g,h]

#print axioms overlap_cap
#print axioms failure_cap
#print axioms seed_failure_harmonic

end Antihydra.MahlerFirstFailure
