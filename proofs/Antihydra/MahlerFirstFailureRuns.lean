import proofs.Antihydra.MahlerOptimalWord

namespace Antihydra.MahlerFirstFailure

open Finset MahlerOptimalWord
open private height_floor from proofs.Antihydra.Proof

/-- Binary words are read in the same little-endian order as the seed score. -/
def readBits (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => e n+2*readBits e k (n+1)

def runBit (m n : ℕ) : ℕ := if n<m then 1 else 0

theorem run_window (k m n : ℕ) :
    readBits (runBit m) k n = 2^(min k (m-n))-1 := by
  induction k generalizing n with
  | zero => simp [readBits]
  | succ k ih =>
    rw [readBits,ih]
    by_cases h : n<m
    · have sub : m-n=(m-(n+1))+1 := by omega
      rw [runBit,if_pos h,sub,show min (k+1) (m-(n+1)+1)=min k (m-(n+1))+1 by omega,pow_succ]
      have hp : 0 < (2:ℕ)^min k (m-(n+1)) := by positivity
      omega
    · simp [runBit,h,show m-n=0 by omega,show m-(n+1)=0 by omega]

theorem count_run (m t : ℕ) : (∑i ∈ range t, runBit m i) = min t m := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,ih,runBit]; split <;> omega

/-- The endpoint is the first failure, including the full prefix-credit constraint. -/
theorem run_first_failure (m : ℕ) :
    (∀ t<3*m+1, t ≤ 3*∑i ∈ range t, runBit m i) ∧
    3*(∑i ∈ range (3*m+1), runBit m i)+1=3*m+1 := by
  simp only [count_run]
  constructor
  · intro t ht
    omega
  · omega

private def wordScore (m n : ℕ) := score (2^(min 11 (m-n))-1)

private theorem scores : score 0=10473 ∧ score 2047=10001 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem crossing : (∑i ∈ range 10, wordScore 10 i) = 18323 := by decide +kernel

/-- Exact score of m initial ones and n zeros, with zero lookahead. -/
theorem run_score (m n : ℕ) (hm : 10≤m) :
    (∑i ∈ range (m+n), score (readBits (runBit m) 11 i)) =
      10001*(m:ℤ)+10473*(n:ℤ)-81687 := by
  simp only [run_window]
  change (∑ i ∈ range (m+n), wordScore m i) = _
  induction m, hm using Nat.le_induction with
  | base =>
    rw [sum_range_add,crossing]
    have h (i : ℕ) : wordScore 10 (10+i)=10473 := by
      simpa [wordScore] using scores.1
    simp only [h,sum_const,card_range,nsmul_eq_mul]
    omega
  | succ m hm ih =>
    rw [show m+1+n=(m+n)+1 by omega,sum_range_succ']
    have shift (i : ℕ) : wordScore (m+1) (i+1)=wordScore m i := by simp [wordScore]
    have head : wordScore (m+1) 0=10001 := by
      simpa [wordScore,Nat.min_eq_left (show 11≤m+1 by omega)] using scores.2
    simp only [shift,ih,head,Nat.cast_succ]
    ring

/-- The two homogeneous blocks approach 30947/30000 after division by 10000N. -/
theorem run_failure_score (m : ℕ) (hm : 10≤m) :
    (∑i ∈ range (3*m+1), score (readBits (runBit m) 11 i))=30947*(m:ℤ)-71214 := by
  have h := run_score m (2*m+1) hm
  rw [show m+(2*m+1)=3*m+1 by omega] at h
  push_cast at h
  omega

private theorem even_scale (t m : ℕ) (e : ∀ j<m, height (t+j) 8%2=0) :
    2^m*height (t+m) 8=3^m*height t 8 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl := ih (fun j hj => e j (by omega))
    have h := e m (by omega)
    have step : 2*height (t+m+1) 8=3*height (t+m) 8 := by rw [height]; omega
    calc
      _ = 2^m*(2*height (t+m+1) 8) := by rw [pow_succ]; ring
      _ = 3*(2^m*height (t+m) 8) := by rw [step]; ring
      _ = _ := by rw [hl,pow_succ]; ring

private theorem odd_div (t r : ℕ) (o : ∀ j<r, height (t+j) 8%2=1) :
    2^r ∣ height t 8-1 := by
  have cop : Nat.Coprime (2^r) (3^r) := ((show Nat.Coprime 2 3 by decide).pow_left r).pow_right r
  exact cop.dvd_of_dvd_mul_left ⟨_,(odd_block_scale t r o).symm⟩

/-- The high-score run pair imposes a single height residue modulo 2^(m+r).
    The factor 3^m multiplying the incoming height is invertible. -/
theorem seed_run_residue (t m r : ℕ) (e : ∀ j<m, height (t+j) 8%2=0)
    (o : ∀ j<r, height (t+m+j) 8%2=1) :
    ∃ v : ℕ, 3^m*height t 8=2^m+2^(m+r)*v := by
  obtain ⟨v,hv⟩ := odd_div (t+m) r o
  have pos := (height_floor (t+m)).1
  have step : height (t+m) 8=1+2^r*v := by omega
  exact ⟨v,by rw [←even_scale t m e,step,pow_add]; ring⟩

set_option exponentiation.threshold 1024 in
/-- A deterministic size exclusion at credit C, for a terminal run pair whose
    first failing digit is the last odd digit. The exponent uses 3^200 < 2^317. -/
theorem seed_terminal_run_size (t m C : ℕ)
    (o : ∀ j<C+2*m+1, height (t+m+j) 8%2=1) :
    200*C+283*m < 117*t+400 := by
  let s := t+m
  let r := C+2*m+1
  have hd := odd_div s r o
  obtain ⟨lo,hi⟩ := height_floor s
  have hle := Nat.le_of_dvd (show 0<height s 8-1 by omega) hd
  have a : (2:ℕ)^(s+r)<3^s*8 := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_left (show 2^r<height s 8 by omega) (by positivity)).trans_le hi
  have b : (3:ℕ)^(s*200)≤2^(s*317) := by
    rw [Nat.mul_comm s 200,Nat.mul_comm s 317,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) s
  have d : (2:ℕ)^((s+r)*200)<2^(s*317+600) := by
    calc
      _ < (3^s*8)^200 := by
        simpa only [pow_mul] using Nat.pow_lt_pow_left a (show 200≠0 by decide)
      _ = 3^(s*200)*8^200 := by rw [mul_pow,pow_mul]
      _ ≤ 2^(s*317)*8^200 := Nat.mul_le_mul_right _ b
      _ = _ := by rw [pow_add]; norm_num
  have expo := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp d
  dsimp [r,s] at expo
  omega

#print axioms run_first_failure
#print axioms run_failure_score
#print axioms seed_run_residue
#print axioms seed_terminal_run_size

end Antihydra.MahlerFirstFailure
