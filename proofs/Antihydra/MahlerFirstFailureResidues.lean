import proofs.Antihydra.MahlerFirstFailureBlocks
import proofs.Antihydra.MahlerFirstFailureRuns
import proofs.Antihydra.MahlerCylinder

namespace Antihydra.MahlerFirstFailure

open MahlerHarmonic MahlerQuarter
open private agree from proofs.Antihydra.Proof
open private low_parity from proofs.Antihydra.MahlerCylinder

private theorem height_add (a b x : ℕ) : height (a+b) x=height b (height a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change 3*height (a+b) x/2=3*height b (height a x)/2
    rw [ih]

private theorem read_agree (e d : ℕ → ℕ) (k t s : ℕ)
    (h : ∀ j<k, e (t+j)=d (s+j)) :
    readBits e k t=readBits d k s := by
  induction k generalizing t s with
  | zero => rfl
  | succ k ih =>
    have head := h 0 (by omega)
    simp only [Nat.add_zero] at head
    simp only [readBits,head]
    rw [ih (t+1) (s+1) (fun j hj => by
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using h (j+1) (by omega))]

private theorem seed_read (k n : ℕ) : word k n=readBits evenBit k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [word,readBits,ih]

private def sixWord (x : ℕ) := readBits (fun j => 1-height j x%2) 6 0

private theorem six_reduce (n : ℕ) : word 6 n=sixWord (height n 8%64) := by
  rw [seed_read]
  apply read_agree
  intro i hi
  simp only [Nat.zero_add,evenBit,MahlerOrbit.p]
  rw [height_add]
  have l := low_parity (k:=6) hi (height n 8%64) (height n 8/64)
  change height i (height n 8%64+64*(height n 8/64))%2=_ at l
  rw [Nat.mod_add_div] at l
  rw [l]

def incoming (a : Fin 3) : ℕ := if a=0 then 14 else if a=1 then 10 else 36
def outgoing (a : Fin 3) : ℕ := if a=0 then 154 else if a=1 then 109 else 406

private theorem lookup : ∀ (a : Fin 3) (r : Fin 64),
    (sixWord r=block a ↔ (r:ℕ)=incoming a) ∧
    ((r:ℕ)=incoming a → height 6 r=outgoing a) := by decide +kernel

/-- For each short high-harmonic block, both the incoming low bits and the
    outgoing congruence are determined; the same quotient is retained. -/
theorem block_residue (n : ℕ) (a : Fin 3) :
    (word 6 n=block a ↔ height n 8%64=incoming a) ∧
    (word 6 n=block a → height (n+6) 8=outgoing a+729*(height n 8/64)) := by
  let r : Fin 64 := ⟨height n 8%64,by omega⟩
  have spec := lookup a r
  rw [six_reduce]
  refine ⟨spec.1,?_⟩
  intro h
  have val := spec.2 (spec.1.mp h)
  have l := (lift 6 (height n 8%64) (height n 8/64)).1
  change height 6 (height n 8%64+64*(height n 8/64))=height 6 r+729*(height n 8/64) at l
  rw [Nat.mod_add_div,val] at l
  exact (height_add n 6 8).trans l

/-- All three high-harmonic blocks end at height one modulo nine. The two
    blocks with the stronger harmonic floor end at one modulo twenty-seven. -/
theorem outgoing_congruences (n : ℕ) (a : Fin 3) (h : word 6 n=block a) :
    height (n+6) 8%9=1 ∧ (a≠0 → height (n+6) 8%27=1) := by
  rw [(block_residue n a).2 h]
  fin_cases a <;> norm_num [outgoing] <;> omega

/-- Even if an arbitrary safe prefix of seed eight is held fixed, the extremal
    tail is realized by genuine integer lifts. Ten extra odd digits fix all
    score windows at the failing endpoint. -/
theorem lifted_first_failure (L C m : ℕ) (safe : ¬haltedBy L 8)
    (initial : credit L 8=C) :
    ∃ s<2^(3*m+C+11), let y := 8+2^L*s
      (∀ j<3*m+C+11, height (L+j) y%2=if j<m then 0 else 1) ∧
      ¬haltedBy (L+(3*m+C)) y ∧ credit (L+(3*m+C+1)) y = -1 := by
  let p (j : ℕ) : ℕ := if j<m then 0 else 1
  have hb (j : ℕ) : p j<2 := by unfold p; split <;> decide
  obtain ⟨s,hs,d⟩ := MahlerCylinder.prescribe L 8 (3*m+C+11) p hb
  let y := 8+2^L*s
  have atL : credit L y=C := (lift L 8 s).2.trans initial
  have cred (t : ℕ) (ht : t≤3*m+C+1) :
      credit (L+t) y=(C:ℤ)+3*(min t m:ℕ)-t := by
    induction t with
    | zero => simpa using atL
    | succ t ih =>
      have step := d t (by omega)
      change height (L+t) y%2=p t at step
      rw [Nat.add_succ,credit,step,ih (by omega)]
      by_cases h : t<m <;> simp [p,h] <;> omega
  refine ⟨s,hs,d,?_,?_⟩
  · rintro ⟨t,ht,neg⟩
    change credit t y<0 at neg
    by_cases h : t≤L
    · have same : credit t y=credit t 8 := agree h 8 s
      exact safe ⟨t,h,same ▸ neg⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show L≤t by omega)
      have val := cred k (by omega)
      omega
  · change credit (L+(3*m+C+1)) y = -1
    rw [cred _ le_rfl]
    push_cast
    omega

#print axioms lifted_first_failure

#print axioms block_residue
#print axioms outgoing_congruences

end Antihydra.MahlerFirstFailure
