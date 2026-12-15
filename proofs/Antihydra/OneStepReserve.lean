import proofs.Antihydra.SeedMillion
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Real.Basic

namespace Antihydra.OneStepReserve

open private block128 endpoint128 from proofs.Antihydra.SeedMillion
open private add_steps from proofs.Antihydra.PrefixCertificate
open private height_floor from proofs.Antihydra.Proof

private theorem checkpoint (t : ℕ) :
    height (1048576+t) 8 = height t endpoint128 ∧
    credit (1048576+t) 8 = 522584+credit t endpoint128 := by
  obtain ⟨hh,hc⟩ := add_steps 1048576 t 8
  rw [block128.1] at hh hc
  rw [SeedMillion.summary.2] at hc
  exact ⟨hh,hc⟩

/-- The two residues determine both valuations using only modulus 24. -/
private theorem local_data :
    (height 3 endpoint128 - 1)%24 = 20 ∧ credit 3 endpoint128 = 6 ∧
    (height 12 endpoint128 - 1)%24 = 20 ∧ credit 12 endpoint128 = 3 := by
  decide +kernel

private theorem valuations {y : ℕ} (h : y%24=20) :
    padicValNat 2 y = 2 ∧ padicValNat 3 y = 0 := by
  have pos : y ≠ 0 := by omega
  have a : 2^2 ∣ y := by change 4 ∣ y; omega
  have b : ¬2^3 ∣ y := by change ¬8 ∣ y; omega
  have lo := (padicValNat_dvd_iff_le (p:=2) pos).mp a
  have hi := mt (padicValNat_dvd_iff_le (p:=2) pos).mpr b
  exact ⟨by omega, padicValNat.eq_zero_of_not_dvd (by omega)⟩

private theorem strictly_grows : StrictMono (fun n => height n 8-1) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have low := (height_floor n).1
  change height n 8-1 < 3*height n 8/2-1
  omega

/-- Two genuine solvent states share the two valuations and their round modulo
    nine. The shifted height increases while the credit drops by three. -/
theorem endpoints :
    let a := 1048579
    let b := 1048588
    let y := fun n => height n 8-1
    y a < y b ∧
    padicValNat 2 (y a)=2 ∧ padicValNat 3 (y a)=0 ∧ a%9=7 ∧
    padicValNat 2 (y b)=2 ∧ padicValNat 3 (y b)=0 ∧ b%9=7 ∧
    credit a 8=522590 ∧ credit b 8=522587 := by
  obtain ⟨ra,ca,rb,cb⟩ := local_data
  obtain ⟨ha,ga⟩ := checkpoint 3
  obtain ⟨hb,gb⟩ := checkpoint 12
  simp only [Nat.reduceAdd] at ha ga hb gb
  rw [←ha] at ra
  rw [←hb] at rb
  rw [ca] at ga
  rw [cb] at gb
  obtain ⟨a₂,a₃⟩ := valuations ra
  obtain ⟨b₂,b₃⟩ := valuations rb
  exact ⟨strictly_grows (by decide),a₂,a₃,by decide,b₂,b₃,by decide,ga,gb⟩

/-- A putative reserve may depend arbitrarily on the two valuations and the
    round modulo nine. Its last argument is the full shifted height. -/
def value (P : ℕ → ℕ → ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  let y := height n 8-1
  P (padicValNat 2 y) (padicValNat 3 y) (n%9) y

private theorem strict_telescope (p c : ℕ → ℝ) (s d : ℕ) (error : ℝ)
    (step : ∀ j, j<d+1 →
      p (s+j+1)-p (s+j) < c (s+j+1)-c (s+j) + error) :
    p (s+(d+1))-p s < c (s+(d+1))-c s + (d+1)*error := by
  induction d with
  | zero => simpa using step 0 (by decide)
  | succ d ih =>
    have h := ih (fun j hj => step j (by omega))
    have t := step (d+1) (by omega)
    rw [←Nat.add_assoc]
    push_cast
    linarith

/-- Every reserve nondecreasing in shifted height on each valuation and clock
    class exceeds the one-step budget by at least one third on an actual round
    of this nine-step segment after the checkpoint. -/
theorem violates_budget (P : ℕ → ℕ → ℕ → ℕ → ℝ)
    (rises : ∀ i j k, Monotone (P i j k)) :
    ∃ n, 1048579 ≤ n ∧ n < 1048588 ∧
      (credit (n+1) 8 : ℝ) - credit n 8 + 1/3 ≤ value P (n+1)-value P n := by
  obtain ⟨grow,a₂,a₃,a₉,b₂,b₃,b₉,ca,cb⟩ := endpoints
  have keep : value P 1048579 ≤ value P 1048588 := by
    dsimp only [value]
    dsimp only at a₂ a₃ b₂ b₃
    rw [a₂,a₃,a₉,b₂,b₃]
    exact rises 2 0 7 grow.le
  by_contra missed
  have steps (j : ℕ) (hj : j<9) :
      value P (1048579+j+1)-value P (1048579+j) <
      (credit (1048579+j+1) 8:ℝ)-credit (1048579+j) 8+1/3 := by
    exact lt_of_not_ge (fun h => missed ⟨_,by omega,by omega,h⟩)
  have window := strict_telescope (value P) (fun n => (credit n 8 : ℝ)) 1048579 8 (1/3) steps
  simp only [Nat.reduceAdd,ca,cb] at window
  norm_num at window
  linarith

/-- Consequently the budget inequality cannot hold at all genuine rounds
    after the certified million-round checkpoint. -/
theorem no_one_step_reserve (P : ℕ → ℕ → ℕ → ℕ → ℝ)
    (rises : ∀ i j k, Monotone (P i j k)) :
    ¬∀ n, 1048576 ≤ n →
      value P (n+1)-value P n ≤ (credit (n+1) 8 : ℝ)-credit n 8 := by
  intro step
  obtain ⟨n,lo,_,bad⟩ := violates_budget P rises
  have upper := step n (by omega)
  linarith

#print axioms endpoints
#print axioms violates_budget
#print axioms no_one_step_reserve

end Antihydra.OneStepReserve
