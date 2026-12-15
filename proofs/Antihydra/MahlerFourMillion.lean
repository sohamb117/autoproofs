import proofs.Antihydra.MahlerEffective

namespace Antihydra.MahlerOrbit.FourMillion

open private initial Reached from proofs.Antihydra.SeedMillion

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4194304

-- The imported generator supplies candidates. Each block is checked by the kernel.
certify_blocks 10 512

theorem summary : ¬haltedBy 4194304 8 ∧ credit 4194304 8 = 2093612 :=
  ⟨block512.2.2,block512.2.1⟩

theorem even_count : evens 4194304 = 2095972 := by
  have hc := summary.2
  rw [credit_eq_evens] at hc
  omega

theorem prefix_bound {N : ℕ} (hN : N ≤ 6287916) : N ≤ 3*evens N := by
  by_cases early : N ≤ 4194304
  · have hn : 0 ≤ credit N 8 := le_of_not_gt (fun h => summary.1 ⟨N,early,h⟩)
    rw [credit_eq_evens] at hn
    omega
  · have mono : Monotone evens := by
      apply monotone_nat_of_le_succ
      intro n
      rw [evens]
      omega
    have count := mono (show 4194304 ≤ N by omega)
    rw [even_count] at count
    omega

/-- The exact endpoint also improves the lower bound on every later fractional-part sum. -/
theorem effective_sum {N k : ℕ} (size : (4194311:ℝ)*growth^k ≤ (N:ℝ)+7) :
    (2095970271645475886:ℝ)/10^12+k < ∑ j ∈ Finset.range N, f j := by
  have h := effective_from_checkpoint (M:=4194304) (N:=N) (k:=k) (by norm_num; exact size)
  rw [even_count] at h
  linarith

#print axioms summary
#print axioms effective_sum

end Antihydra.MahlerOrbit.FourMillion
