import proofs.Antihydra.GenerationLastExit
import proofs.Antihydra.AcceleratedTerminalPlateau

namespace Antihydra.ClockedWidthRecovery

open AcceleratedReturn AcceleratedTerminalPlateau GenerationLastExit
open private height_floor from proofs.Antihydra.Proof
open private low from proofs.Antihydra.GenerationLastExit
open private add_steps from proofs.Antihydra.PrefixCertificate
open private order_at_entry from proofs.Antihydra.AcceleratedTerminalPlateau

private theorem track (u d : ℕ) : height d (u+1)=Z^[d] u+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [height,ih,Function.iterate_succ_apply']
    unfold Z
    omega

private theorem first_three (k : ℕ) :
    credit 3 (8*k+1)= -3 ∧ height 3 (8*k+1)=27*k+1 ∧
    ∀ i≤3, -3≤credit i (8*k+1) := by
  constructor
  · simp [credit,height]
    split_ifs <;> omega
  constructor
  · simp [height];omega
  · intro i lim
    have h := credit_lower 0 i (8*k+1)
    simp [credit] at h
    omega

private theorem block_neutral {u : ℕ} (pat : neutral u) :
    credit 3 (u+1)=0 ∧ ∀ i≤3, 0≤credit i (u+1) := by
  have r := (neutral_iff _).mp pat
  constructor
  · simp [credit,height];split_ifs <;> omega
  · intro i lim
    interval_cases i <;> simp [credit,height] <;> split_ifs <;> omega

private theorem block_exit {u : ℕ} (hit : u%2=1) (extra : Z u%2=1 ∨ Z (Z u)%2=1) :
    3≤credit 3 (u+1) ∧ ∀ i≤3, 0≤credit i (u+1) := by
  unfold Z at extra
  constructor
  · simp [credit,height];split_ifs <;> omega
  · intro i lim
    interval_cases i <;> simp [credit,height] <;> split_ifs <;> omega

private theorem neutral_run (u j : ℕ) (bound : j≤order u/3) :
    credit (3*j) (u+1)=0 ∧ ∀ i≤3*j, 0≤credit i (u+1) := by
  induction j with
  | zero => simp [credit]
  | succ j ih =>
    obtain ⟨end0,safe⟩ := ih (by omega)
    obtain ⟨neutralEnd,neutralSafe⟩ := block_neutral (neutral_at (u:=u) (j:=j) (by omega))
    have len : 3*(j+1)=3*j+3 := by omega
    constructor
    · rw [len,(add_steps (3*j) 3 (u+1)).2,end0,track,neutralEnd,zero_add]
    · intro i lim
      by_cases old : i≤3*j
      · exact safe i old
      have m : 3*j+(i-3*j)=i := by omega
      rw [←m,(add_steps (3*j) (i-3*j) (u+1)).2,end0,track,zero_add]
      exact neutralSafe _ (by omega)

/-- From 8k+1, valuation classes 1 and 2 modulo 3 guarantee a return
to the starting credit after 6+3*floor(v/3) rounds. The debt before the
return never exceeds three, even when v is arbitrarily large. -/
theorem recovery {k : ℕ} (favourable : (padicValNat 2 (57*k+1))%3≠0) :
    let d := 6+3*(padicValNat 2 (57*k+1)/3)
    0≤credit d (8*k+1) ∧ ∀ i≤d, -3≤credit i (8*k+1) := by
  let u := 27*k
  let j := order u/3
  let x := 8*k+1
  have val : order u=padicValNat 2 (57*k+1) := order_at_entry k
  have ex := exit_other (u:=u) (by rwa [val])
  obtain ⟨exitGain,exitSafe⟩ := block_exit ex.1 ex.2
  change 3≤credit 3 ((Z^[3*j]) u+1) at exitGain
  change ∀ i≤3, 0≤credit i ((Z^[3*j]) u+1) at exitSafe
  obtain ⟨zero,midSafe⟩ := neutral_run u j le_rfl
  obtain ⟨loss,first,early⟩ := first_three k
  have clock : 6+3*(padicValNat 2 (57*k+1)/3)=3+(3*j+3) := by dsimp [j];rw [val];omega
  dsimp only
  rw [clock]
  constructor
  · rw [(add_steps 3 (3*j+3) x).2,loss,first,(add_steps (3*j) 3 (u+1)).2,zero,track]
    omega
  · intro i lim
    by_cases atStart : i≤3
    · exact early i atStart
    have im : 3+(i-3)=i := by omega
    rw [←im,(add_steps 3 (i-3) x).2,loss,first]
    by_cases prior : i-3≤3*j
    · have h := midSafe (i-3) prior
      change -3≤ -3+credit (i-3) (u+1)
      omega
    have jm : 3*j+(i-3-3*j)=i-3 := by omega
    rw [←jm,(add_steps (3*j) (i-3-3*j) (u+1)).2,zero,track]
    have h := exitSafe (i-3-3*j) (by omega)
    change -3≤ -3+(0+credit (i-3-3*j) ((Z^[3*j]) u+1))
    omega

/-- Every last exit from a width at least four forces the opposite
valuation class. This holds even when the recovery macro could extend
beyond the unknown first failure. -/
theorem last_order {T N w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 4≤w) (failure : credit N 8= -1) :
    ∃ k, height (last N w) 8=8*k+1 ∧ padicValNat 2 (57*k+1)%3=0 := by
  let s := last N w
  have divides := three_odds prior fit (show 3≤w by omega) failure
  obtain ⟨k,h⟩ := divides
  have pos : 8≤height s 8 := (height_floor s).1
  have shape : height s 8=8*k+1 := by change height s 8-1=8*k at h;omega
  refine ⟨k,shape,?_⟩
  by_contra bad
  let d := 6+3*(padicValNat 2 (57*k+1)/3)
  obtain ⟨gain,safe⟩ := recovery bad
  obtain ⟨_,room,level,decline⟩ := schedule prior fit (show 0<w by omega) failure
  by_cases past : s+d≤N
  · have late := low (N:=N) (w:=w) (t:=s+d) (by dsimp [s,d];omega) past
    rw [(add_steps s d 8).2,shape] at late
    change 0≤credit d (8*k+1) at gain
    change credit s 8=(w:ℤ)-1 at level
    omega
  · have dn : N-s≤d := by omega
    have keep := safe (N-s) dn
    have shift := (add_steps s (N-s) 8).2
    rw [show s+(N-s)=N by dsimp [s];omega,shape,failure] at shift
    change credit s 8=(w:ℤ)-1 at level
    omega

#print axioms recovery
#print axioms last_order

end Antihydra.ClockedWidthRecovery
