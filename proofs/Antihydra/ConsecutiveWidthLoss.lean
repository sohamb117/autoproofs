import proofs.Antihydra.ClockedWidthRecovery
import proofs.Antihydra.SeedMillion

set_option Elab.async false

namespace Antihydra.ConsecutiveWidthLoss

open AcceleratedReturn AcceleratedTerminalPlateau
open private first_three neutral_run track from proofs.Antihydra.ClockedWidthRecovery
open private order_at_entry from proofs.Antihydra.AcceleratedTerminalPlateau
open private add_steps valid_evaluate from proofs.Antihydra.PrefixCertificate

private theorem signal_at {u j : ℕ} (bound : j ≤ order u / 3) :
    8^j * (19 * Z^[3*j] u + 9) = 27^j * (19*u + 9) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (by omega)
    have step := transfer (neutral_at (u := u) (j := j) (by omega))
    rw [show 3*(j+1) = 3+3*j by omega, Function.iterate_add_apply]
    calc 8^(j+1) * (19 * Z^[3] (Z^[3*j] u) + 9)
          = 8^j * (8 * (19 * Z^[3] (Z^[3*j] u) + 9)) := by ring
      _ = 27 * (8^j * (19 * Z^[3*j] u + 9)) := by rw [step]; ring
      _ = 27^(j+1) * (19*u + 9) := by rw [prev]; ring

/-- When the entry valuation is exactly 3r, the loss of four credits and the
    shifted terminal height are both explicit in the odd quotient q. -/
theorem loss {k r q : ℕ} (val : padicValNat 2 (57*k+1) = 3*r)
    (quotient : 57*k+1 = 8^r*q) :
    credit (4+3*r) (8*k+1) = -4 ∧
    38*(height (4+3*r) (8*k+1)-1)+27 = 27^(r+1)*q := by
  let u := 27*k
  let t := Z^[3*r] u
  have ord : order u = 3*r := (order_at_entry k).trans val
  have even : t%2 = 0 := by
    have h := (exit_even_iff u).mpr (by omega)
    have index : order u / 3 = r := by omega
    simpa only [index, t] using h
  have raw := signal_at (u := u) (j := r) (by omega)
  have base : 19*u+9 = 9*(57*k+1) := by dsimp [u]; ring
  change 8^r*(19*t+9) = 27^r*(19*u+9) at raw
  have signal : 19*t+9 = 9*(27^r*q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 8^r by positivity)
    calc 8^r*(19*t+9) = 27^r*(19*u+9) := raw
      _ = 8^r*(9*(27^r*q)) := by rw [base,quotient]; ring
  obtain ⟨initial, landing, _⟩ := first_three k
  have neutralCredit := (neutral_run u r (by omega)).1
  have land : height (3*r) (u+1) = t+1 := track u (3*r)
  have lastCredit : credit 1 (t+1) = -1 := by simp [credit,height]; omega
  have clock : 4+3*r = 3+(3*r+1) := by omega
  constructor
  · rw [clock,(add_steps 3 (3*r+1) (8*k+1)).2,initial,landing]
    change -3+credit (3*r+1) (u+1) = -4
    rw [(add_steps (3*r) 1 (u+1)).2,neutralCredit,land,lastCredit]
    decide
  · rw [clock,(add_steps 3 (3*r+1) (8*k+1)).1,landing]
    change 38*(height (3*r+1) (u+1)-1)+27 = _
    rw [(add_steps (3*r) 1 (u+1)).1,land,track,Nat.add_sub_cancel,pow_succ]
    have evStep : 2*Z t = 3*t := by unfold Z; omega
    change 38*Z t+27 = 27^r*27*q
    nlinarith only [signal, evStep]

/-- Adjacent losing blocks obey one equation with constant defect 65, including
    pairs with unequal numbers of neutral triples. -/
theorem consecutive {k k' r r' q q' : ℕ}
    (val : padicValNat 2 (57*k+1) = 3*r) (quotient : 57*k+1 = 8^r*q)
    (adjacent : height (4+3*r) (8*k+1) = 8*k'+1)
    (nextQuotient : 57*k'+1 = 8^r'*q') :
    3^(4+3*r)*q = 2^(4+3*r')*q'+65 := by
  have endpoint := (loss val quotient).2
  rw [adjacent,Nat.add_sub_cancel,pow_succ] at endpoint
  rw [pow_add,pow_add,pow_mul,pow_mul]
  norm_num
  nlinarith only [endpoint,nextQuotient]


private def run : ℕ → ℕ → ℤ → ℕ × ℤ
  | 0, x, c => (x,c)
  | n+1, x, c => run n (3*x/2) (c + if x%2=0 then 2 else -1)

private theorem run_eq (n x : ℕ) (c : ℤ) :
    run n x c = (height n x, c+credit n x) := by
  induction n generalizing x c with
  | zero => simp [run,height,credit]
  | succ n ih =>
    rw [run,ih,show n+1=1+n by omega,(add_steps 1 n x).1,(add_steps 1 n x).2]
    simp [height,credit,add_assoc]

open private endpoint3 block3 from proofs.Antihydra.SeedMillion

private noncomputable def anchor := PrefixCertificate.evaluate 11 endpoint3
private noncomputable def sample (d : ℕ) :=
  run d anchor.last (credit 24576 8 + anchor.change)

private theorem sample_eq (d : ℕ) :
    sample d = (height (26624+d) 8, credit (26624+d) 8) := by
  obtain ⟨hl,hc,_⟩ := valid_evaluate 11 endpoint3
  have a : height 26624 8 = anchor.last := calc
    height (24576+2048) 8 = height 2048 (height 24576 8) := (add_steps 24576 2048 8).1
    _ = anchor.last := by rw [block3.1]; exact hl
  have b : credit 26624 8 = credit 24576 8 + anchor.change := calc
    credit (24576+2048) 8 = credit 24576 8 + credit 2048 (height 24576 8) :=
      (add_steps 24576 2048 8).2
    _ = credit 24576 8 + anchor.change := by rw [block3.1]; exact congrArg (credit 24576 8 + ·) hc
  rw [sample,run_eq,(add_steps 26624 d 8).1,(add_steps 26624 d 8).2,a,b]

private def observed (a b c : ℕ × ℤ) : Prop :=
  (a.1-1)%128 = 120 ∧ (b.1-1)%128 = 120 ∧
  a.2 = 13177 ∧ b.2 = 13173 ∧ c.2 = 13169

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem sample_values : observed (sample 111) (sample 118) (sample 125) := by
  simp only [observed,sample,block3.2.1]
  decide +kernel

private def state (n : ℕ) := (height n 8, credit n 8)

private theorem observe (i j k : ℕ) (h : observed (sample i) (sample j) (sample k)) :
    observed (state (26624+i)) (state (26624+j)) (state (26624+k)) := by
  change observed (_,_) (_,_) (_,_)
  rwa [←sample_eq i,←sample_eq j,←sample_eq k]

private theorem expose (i j k : ℕ) (h : observed (state i) (state j) (state k)) :
    (height i 8 - 1)%128 = 120 ∧ (height j 8 - 1)%128 = 120 ∧
    credit i 8 = 13177 ∧ credit j 8 = 13173 ∧ credit k 8 = 13169 := h

/-- The genuine seed suffers two adjacent seven-round losses. The two height
    residues both encode the word 0001000. The credit drops by eight. -/
theorem seed_pair :
    (height 26735 8 - 1)%128 = 120 ∧ (height 26742 8 - 1)%128 = 120 ∧
    credit 26735 8 = 13177 ∧ credit 26742 8 = 13173 ∧ credit 26749 8 = 13169 :=
  expose 26735 26742 26749 (observe 111 118 125 sample_values)

#print axioms seed_pair

#print axioms loss
#print axioms consecutive

end Antihydra.ConsecutiveWidthLoss
