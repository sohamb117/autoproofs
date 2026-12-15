import proofs.Antihydra.ClusterArithmetic

namespace Antihydra.ClusterPrefix

open Finset OrbitWindow QuantitativeWindows ClusterArithmetic

/-- Absolute times of even seed-8 heights in the prefix ending at round 2n. -/
def times (n : ℕ) : Finset ℕ :=
  (range (2*n)).filter (fun t => height t 8 % 2 = 0)

def leader (n : ℕ) : ℕ := 7*3^(2*n)

theorem mem_times {n t : ℕ} : t ∈ times n ↔ t < 2*n ∧ height t 8 % 2 = 0 := by
  simp [times]

theorem times_nonempty {n : ℕ} (hn : 0 < n) : (times n).Nonempty :=
  ⟨0, mem_times.mpr ⟨by omega,by decide⟩⟩

theorem times_card (n : ℕ) : (times n).card = evens (2*n) := by
  simpa [times,evens] using (evens_window_card 0 (2*n)).symm

/-- The leader and the genuine digit coordinates sum to the scaled height. -/
theorem prefix_identity (n : ℕ) :
    leader n + cluster n (times n) = scaled (2*n) := by
  have h := scaled_window 0 (2*n)
  simp only [Nat.zero_add,show scaled 0 = 7 by rfl] at h
  have eq : cluster n (times n) = weightSum 0 (2*n) := by
    unfold cluster times weightSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases even : height t 8 % 2 = 0 <;> simp [weight,digit,even]
  rw [eq,h,leader,Nat.mul_comm 7]

/-- The last even time controls the endpoint of every genuine prefix. -/
theorem last_even_bound (n : ℕ) (hs : (times n).Nonempty) :
    2^(2*n) ≤ 8*3^((times n).max' hs+1) := by
  let b := (times n).max' hs
  let s := b+1
  let r := 2*n-s
  have hb : b < 2*n := (mem_times.mp ((times n).max'_mem hs)).1
  have end_eq : s+r = 2*n := by dsimp [s,r]; omega
  have odd : ∀ j < r, height (s+j) 8 % 2 = 1 := by
    intro j hj
    have lt : s+j < 2*n := by omega
    by_contra! h
    have mem : s+j ∈ times n := mem_times.mpr ⟨lt,by omega⟩
    have hle : s+j ≤ b := (times n).le_max' (s+j) mem
    dsimp [s] at hle
    omega
  have scaled_run := odd_block_scale s r odd
  have cop : Nat.Coprime (2^r) (3^r) :=
    ((by decide : Nat.Coprime 2 3).pow_left r).pow_right r
  have div : 2^r ∣ height s 8 - 1 := cop.dvd_of_dvd_mul_left ⟨_,scaled_run.symm⟩
  have hpos : 0 < height s 8 - 1 := by
    have h := (scaled_bounds s).1
    unfold scaled at h
    by_contra! hzero
    rw [show height s 8 - 1 = 0 by omega,Nat.mul_zero] at h
    have : 0 < 7*3^s := by positivity
    omega
  calc
    2^(2*n) = 2^s * 2^r := by rw [←pow_add,end_eq]
    _ ≤ scaled s := Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos div)
    _ ≤ 8*3^s := (Nat.le_add_right _ _).trans (scaled_bounds s).2

/-- A cluster whose first time is a has size at most 3^(2n) times (2/3)^a. -/
theorem cluster_ratio_upper (n : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (hwin : ∀ t ∈ S, t < 2*n) :
    cluster n S * 3^(S.min' hS) ≤ 2^(S.min' hS) * 3^(2*n) := by
  let a := S.min' hS
  let b := S.max' hS
  have hab : a ≤ b := S.min'_le _ (S.max'_mem hS)
  have hb : b < 2*n := hwin b (S.max'_mem hS)
  obtain ⟨_,hfac,_,hub,_⟩ := cluster_spec n S hS hwin
  have hu : unitPart S a b ≤ 3^(b-a+1) := Nat.le_trans (Nat.le_add_right _ _) hub
  have power : (2*n-1-b)+(b-a+1)+a = 2*n := by omega
  calc cluster n S * 3^a = 2^a * 3^(2*n-1-b) * unitPart S a b * 3^a := by rw [hfac]
       _ ≤ 2^a * 3^(2*n-1-b) * 3^(b-a+1) * 3^a :=
         Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
       _ = 2^a * (3^(2*n-1-b) * 3^(b-a+1) * 3^a) := by ring
       _ = 2^a * 3^(2*n) := by rw [←pow_add, ←pow_add, power]

/-- The leader dominates every finite cluster of distinct times in the prefix. -/
theorem cluster_le_leader (n : ℕ) (S : Finset ℕ) (hwin : ∀ t ∈ S, t < 2*n) :
    cluster n S ≤ leader n := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [cluster]
  · let a := S.min' hS
    have h := cluster_ratio_upper n S hS hwin
    have hp : 2^a ≤ 3^a := Nat.pow_le_pow_left (by decide) _
    have ht : cluster n S ≤ 3^(2*n) := by
      apply le_of_mul_le_mul_right (a := 3^a) _ (by positivity)
      calc cluster n S * 3^a ≤ 2^a * 3^(2*n) := h
           _ ≤ 3^a * 3^(2*n) := Nat.mul_le_mul_right _ hp
           _ = _ := Nat.mul_comm _ _
    unfold leader
    omega

#print axioms prefix_identity
#print axioms last_even_bound
#print axioms cluster_ratio_upper

end Antihydra.ClusterPrefix
