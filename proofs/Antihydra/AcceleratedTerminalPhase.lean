import proofs.Antihydra.AcceleratedTerminalForest
import proofs.Antihydra.AcceleratedNeighborIntervals

namespace Antihydra.AcceleratedTerminalPhase

open AcceleratedTerminalForest AcceleratedNeighborIntervals AcceleratedDouble
open private shift_step from proofs.Antihydra.Proof

theorem terminal_multiple {N : ℕ} (h : First N) (hn : 6≤N) : 27∣shifted N := by
  have choices := six_residues h hn
  omega

theorem previous_residues {n : ℕ} (h : First (n+1)) (hn : 5≤n) :
    shifted n%486=0 ∨ shifted n%486=108 ∨ shifted n%486=162 ∨ shifted n%486=396 := by
  have choices := six_residues h (by omega)
  have step := shift_step n
  change 2*shifted (n+1)=3*shifted n+(height n 8%2==0).toNat at step
  have bound : (height n 8%2==0).toNat≤1 := by cases (height n 8%2==0) <;> decide
  omega

/-- At either potential crossing the doubled endpoint has known class zero
    modulo nine; only two of the three half-length classes are relevant. -/
theorem fixed_phase {d : ℕ} (hd : 3≤d) (fail : First (2*d+2) ∨ First (2*d+3)) :
    d%3≠0 ∧ 9∣shifted (2*d+2) ∧
    0∈hitStarts (by omega : 0<d) 7 0 ((2*d+2)/3) (seedWidth d) := by
  have details : d%3≠0 ∧ 9∣shifted (2*d+2) ∧ evens (2*d+2)≤(2*d+2)/3 := by
    rcases fail with even|odd
    · have eq := first_exact even
      have div := terminal_multiple even (by omega)
      omega
    · have eq := first_exact odd
      have p := previous_residues (n:=2*d+2) (by exact odd) (by omega)
      have grow : evens (2*d+2)≤evens (2*d+3) := Nat.le_add_right _ _
      omega
  refine ⟨details.1,details.2.1,?_⟩
  have hit := seed_hits_zero hd details.2.2
  rwa [Nat.mod_eq_zero_of_dvd details.2.1] at hit

/-- Clearing one numerical residue class at the relevant half-lengths
    is sufficient to establish the complete seed-8 prefix inequality. -/
theorem safe_of_fixed_phase
    (clear : ∀ d (hd : 3≤d), d%3≠0 →
      0∉hitStarts (by omega : 0<d) 7 0 ((2*d+2)/3) (seedWidth d)) :
    ∀ n, n≤3*evens n := by
  by_contra! ex
  let N := Nat.find ex
  have first : First N := ⟨Nat.find_spec ex,fun t ht => by
    have h := Nat.find_min ex ht
    omega⟩
  have large : 8≤N := by
    by_contra! small
    have pw := first.1
    interval_cases N <;> revert pw <;> decide
  let d := (N-2)/2
  have hd : 3≤d := by dsimp [d]; omega
  have shape : N=2*d+2 ∨ N=2*d+3 := by dsimp [d]; omega
  have fail : First (2*d+2) ∨ First (2*d+3) := shape.elim (fun e => Or.inl (e ▸ first))
    (fun e => Or.inr (e ▸ first))
  have hit := fixed_phase hd fail
  exact clear d hd hit.1 hit.2.2

#print axioms previous_residues
#print axioms fixed_phase
#print axioms safe_of_fixed_phase

end Antihydra.AcceleratedTerminalPhase
