import proofs.Antihydra.AcceleratedEnvelope
import proofs.Antihydra.AcceleratedTerminalContacts
import proofs.Antihydra.AcceleratedTerminalPlateau

namespace Antihydra.AcceleratedTerminalOctal

open AcceleratedTerminalContacts AcceleratedTerminalPlateau

/-- On descending contacts only, this congruence is equivalent to failure
    somewhere on the seed orbit. -/
theorem failure_iff_valuation :
    (∃ N, 3*evens N<N) ↔ ∃ t k, Descent t k ∧ padicValNat 2 (57*k+1)%3=0 := by
  rw [failure_iff_descent]
  constructor
  · rintro ⟨t,k,h,tail⟩
    exact ⟨t,k,h,(drops_iff k).mp tail⟩
  · rintro ⟨t,k,h,valuation⟩
    exact ⟨t,k,h,(drops_iff k).mpr valuation⟩

theorem timed_drop {t k : ℕ} (d : Descent t k) (bad : padicValNat 2 (57*k+1)%3=0) :
    let N := 3*t+4+padicValNat 2 (57*k+1)
    3*evens N<N := by
  obtain ⟨r,run,last⟩ := (drops_iff _).mpr bad
  have len := drop_length run last
  have stamp : 3*t+4+padicValNat 2 (57*k+1)=3*(t+1+r)+1 := by omega
  exact stamp ▸ descent_fails d run last

/-- A first failure has an exactly located last descending block. Its entrance
    occurs after (N−log₂(912))log₃(2) ordinary rounds. -/
theorem first_localized {N : ℕ} (hf : AcceleratedTerminalForest.First N) :
    ∃ t k, Descent t k ∧ N=3*t+4+padicValNat 2 (57*k+1) ∧ 2^N<912*3^(3*t) := by
  obtain ⟨t,k,r,d,eq,run,last⟩ := first_descent hf
  have len := drop_length run last
  have stamp : N=3*t+4+padicValNat 2 (57*k+1) := by omega
  have band := (AcceleratedEnvelope.local_band 7 (3*t)).2
  have same : AcceleratedReturn.Z^[3*t] 7=AcceleratedDouble.shifted (3*t) := by
    simpa only [Nat.zero_add,show AcceleratedDouble.shifted 0=7 by decide] using (future 0 (3*t)).symm
  rw [same,d.2] at band
  have pos : 0<(2:ℕ)^(3*t) := by positivity
  have scaled : 2^(3*t)*(57*k+1)<57*3^(3*t) := by nlinarith only [band,pos]
  have powBound := Nat.le_of_dvd (by omega : 0<57*k+1) (pow_padicValNat_dvd (p:=2) (n:=57*k+1))
  refine ⟨t,k,d,stamp,?_⟩
  calc 2^N=16*(2^(3*t)*2^(padicValNat 2 (57*k+1))) := by
         rw [stamp,pow_add,pow_add]; ring
       _ ≤ 16*(2^(3*t)*(57*k+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ powBound)
       _ < 16*(57*3^(3*t)) := Nat.mul_lt_mul_of_pos_left scaled (by decide)
       _ = _ := by ring

def digit (p : Fin 6) : ℕ := ![7,6,7,0,1,0] p
def carry (p : Fin 6) : ℕ := ![1,50,49,56,7,8] p
def next (p : Fin 6) : Fin 6 := ⟨(p.val+1)%6,Nat.mod_lt _ (by decide)⟩

private theorem tables : ∀ p : Fin 6, 0<carry p ∧ digit p<8 ∧
    57*digit p+carry p=8*carry (next p) := by decide

private theorem signal_step {k : ℕ} {p : Fin 6} (matchDigit : k%8=digit p) :
    57*k+carry p=8*(57*(k/8)+carry (next p)) := by
  have table := (tables p).2.2
  have div := Nat.mod_add_div k 8
  omega

/-- Read octal digits from least significant to most significant. A match
    advances the six-state cycle, and a mismatch returns its parity test. -/
def badOctal (p : Fin 6) (k : ℕ) : Bool :=
  if h : k%8=digit p then badOctal (next p) (k/8)
  else (k%2 != digit p%2)
termination_by 57*k+carry p
decreasing_by
  have eq := signal_step h
  have pos := (tables (next p)).1
  omega

private theorem order_low {n : ℕ} (hn : 0<n) (low : ¬8∣n) :
    padicValNat 2 n%3=0 ↔ n%2=1 := by
  have upper : padicValNat 2 n<3 := by
    by_contra! hi
    exact low ((padicValNat_dvd_iff_le (p:=2) (by omega : n≠0)).mpr hi)
  have even : 2∣n ↔ 1≤padicValNat 2 n := by
    simpa using (padicValNat_dvd_iff_le (p:=2) (n:=1) (by omega : n≠0) :
      2^1∣n ↔ 1≤padicValNat 2 n)
  omega

theorem badOctal_spec (p : Fin 6) (k : ℕ) :
    badOctal p k=true ↔ padicValNat 2 (57*k+carry p)%3=0 := by
  rw [badOctal]
  split
  next h =>
    rw [badOctal_spec (next p) (k/8),signal_step h,
      padicValNat.mul (by decide : (8:ℕ)≠0) (by have := (tables (next p)).1; omega)]
    have eight : padicValNat 2 8=3 := by change padicValNat 2 (2^3)=3; rw [padicValNat.prime_pow]
    rw [eight]
    omega
  next h =>
    have t := tables p
    have low : ¬8∣57*k+carry p := by omega
    have pos : 0<57*k+carry p := by omega
    rw [order_low pos low]
    simp only [bne_iff_ne]
    omega
termination_by 57*k+carry p
decreasing_by
  have eq := signal_step (p:=p) (k:=k) (by assumption)
  have pos := (tables (next p)).1
  omega

/-- The original all-prefix conjecture, expressed using one regular language
    of octal quotients at the actual descending contacts. -/
theorem safe_iff_octal :
    (∀ N, N≤3*evens N) ↔ ∀ t k, Descent t k → badOctal 0 k=false := by
  have init : carry 0=1 := by decide
  constructor
  · intro safe t k d
    by_contra! bad
    have v := (badOctal_spec 0 k).mp (by simpa using bad)
    rw [init] at v
    obtain ⟨n,fail⟩ := failure_iff_valuation.mpr ⟨t,k,d,v⟩
    exact (Nat.not_lt_of_ge (safe n)) fail
  · intro ok n
    by_contra! fail
    obtain ⟨t,k,d,v⟩ := failure_iff_valuation.mp ⟨n,fail⟩
    have bad := (badOctal_spec 0 k).mpr (by simpa [init] using v)
    rw [ok t k d] at bad
    contradiction

/-- The real seed has an adverse arithmetic quotient at round 36, with
    block surplus eight. Only quotients at surplus one trigger the criterion. -/
theorem seed_round_thirty_six :
    AcceleratedDouble.shifted 36=8*2147082 ∧ evens 36=20 ∧ badOctal 0 2147082=true := by
  refine ⟨by decide,by decide,?_⟩
  rw [badOctal]
  decide

#print axioms timed_drop
#print axioms first_localized
#print axioms seed_round_thirty_six
#print axioms failure_iff_valuation
#print axioms badOctal_spec
#print axioms safe_iff_octal

end Antihydra.AcceleratedTerminalOctal
