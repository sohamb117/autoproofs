import proofs.Antihydra.MahlerNextEven

namespace Antihydra.GenerationExtinction

open MahlerQuarter MahlerNextEven
open private block from proofs.Antihydra.MahlerNextEven
open private height_floor from proofs.Antihydra.Proof

/-- Processing all nodes discovered by time n ends at this ordinary-time index. -/
def edge (n : ℕ) := 3*evens n+1

/-- Ordinary starting time of generation k in the seed's ternary tree. -/
def endpoint : ℕ → ℕ
  | 0 => 0
  | k+1 => edge (endpoint k)

def width (k : ℕ) := endpoint (k+1)-endpoint k

private theorem even_mono : Monotone evens := by
  apply monotone_nat_of_le_succ
  intro n
  rw [evens_step]
  omega

private theorem edge_mono : Monotone edge := by
  intro a b le
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (even_mono le)

theorem forward (k : ℕ) : endpoint k≤endpoint (k+1) := by
  induction k with
  | zero => decide
  | succ k previous => exact edge_mono previous

theorem end_eq (k : ℕ) : endpoint k+width k=endpoint (k+1) :=
  Nat.add_sub_of_le (forward k)

theorem bank_at_start (k : ℕ) : credit (endpoint k) 8=(width k:ℤ)-1 := by
  have h := forward k
  rw [credit_eq_evens,width,Nat.cast_sub h]
  change 3*↑(evens (endpoint k))-(endpoint k:ℤ)=↑(3*evens (endpoint k)+1)-(endpoint k:ℤ)-1
  push_cast
  ring

/-- No ordinary round strictly before a generation endpoint has negative credit,
even if the extended orbit is continued after the machine's first failure. -/
theorem safe_before {k m : ℕ} (lt : m<endpoint k) : 0≤credit m 8 := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    by_cases early : m<endpoint k
    · exact ih early
    · have le := even_mono (show endpoint k≤m by omega)
      change m<3*evens (endpoint k)+1 at lt
      rw [credit_eq_evens]
      omega

/-- Each hit in the current generation produces three nodes in the next. -/
theorem children (k : ℕ) :
    width (k+1)=3*(evens (endpoint (k+1))-evens (endpoint k)) := by
  have mono := even_mono (forward k)
  unfold width
  change 3*evens (endpoint (k+1))+1-(3*evens (endpoint k)+1)=_
  omega

private theorem no_hit_iff (s L : ℕ) : evens (s+L)=evens s ↔ L≤gap s := by
  constructor
  · intro same
    by_contra! long
    have bound := even_mono (show nextEven s+1≤s+L by unfold nextEven; omega)
    have initial := even_mono (show s≤nextEven s by unfold nextEven; omega)
    rw [evens_step,next_hit] at bound
    omega
  · intro short
    have h := (block s L short).1
    rw [credit_eq_evens,credit_eq_evens] at h
    push_cast at h
    omega

theorem sterile_iff (k : ℕ) : width (k+1)=0 ↔ width k≤gap (endpoint k) := by
  rw [children,← no_hit_iff,end_eq]
  have mono := even_mono (forward k)
  omega

/-- Exactly the first negative round, including all earlier ordinary rounds. -/
def firstAt (n : ℕ) := credit n 8<0 ∧ ∀ m<n, 0≤credit m 8

theorem sterile_first {k : ℕ} (sterile : width (k+1)=0) :
    firstAt (endpoint (k+1)) := by
  have h := bank_at_start (k+1)
  rw [sterile,Nat.cast_zero] at h
  exact ⟨by omega,fun _ lt => safe_before lt⟩

private theorem fixed_of_halts (halt : ∃ n, haltedBy n 8) : ∃ k, width k=0 := by
  by_contra no
  obtain ⟨_,n,_,bad⟩ := halt
  have grows (k : ℕ) : k≤endpoint k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have pos : width k≠0 := fun z => no ⟨k,z⟩
      have step := end_eq k
      omega
  have safe := safe_before (k:=n+1) (m:=n) (by have := grows (n+1); omega)
  omega

/-- A strictly pre-failure witness needs one divisibility test per generation. -/
theorem halts_iff_sterile : (∃ n, haltedBy n 8) ↔
    ∃ k, 0<width k ∧ width k≤padicValNat 2 (height (endpoint k) 8-1) := by
  constructor
  · intro halt
    classical
    let ex := fixed_of_halts halt
    let i := Nat.find ex
    have z : width i=0 := Nat.find_spec ex
    have first (j : ℕ) (lt : j < i) : width j≠0 := Nat.find_min ex lt
    have init : width 0=1 := by decide
    have nonzero : i≠0 := by
      intro eq
      rw [eq,init] at z
      contradiction
    have posi : 0 < i := Nat.pos_of_ne_zero nonzero
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt posi)
    have prior := first k (by omega)
    rw [eq] at z
    exact ⟨k,by omega,(sterile_iff k).mp z⟩
  · rintro ⟨k,_,hit⟩
    have fail := (sterile_first ((sterile_iff k).mpr hit)).1
    exact ⟨_,_,le_rfl,fail⟩

theorem first_of_divisible {k : ℕ} (dvd : 2^(width k)∣height (endpoint k) 8-1) :
    firstAt (endpoint (k+1)) := by
  have pos := (height_floor (endpoint k)).1
  have len : width k≤gap (endpoint k) := (padicValNat_dvd_iff_le (p:=2) (by omega)).1 dvd
  exact sterile_first ((sterile_iff k).mpr len)

/-- Boundedness of a monotone sequence of generation endpoints suffices to
establish the existence of the first failure without computing its index. -/
theorem halts_iff_bounded_clock : (∃ n, haltedBy n 8) ↔ ∃ M, ∀ k, endpoint k≤M := by
  constructor
  · rintro ⟨_,n,_,bad⟩
    refine ⟨n,fun k => ?_⟩
    by_contra! large
    exact (not_lt_of_ge (safe_before large)) bad
  · rintro ⟨M,bound⟩
    by_contra none
    have grows (k : ℕ) : k≤endpoint k := by
      induction k with
      | zero => decide
      | succ k ih =>
        have positive : 0<width k := by
          by_contra! small
          have bank := bank_at_start k
          have bad : credit (endpoint k) 8<0 := by omega
          exact none ⟨_,_,le_rfl,bad⟩
        have step := end_eq k
        omega
    have cap := bound (M+1)
    have contradiction := grows (M+1)
    omega

#print axioms halts_iff_bounded_clock
#print axioms safe_before
#print axioms bank_at_start
#print axioms children
#print axioms sterile_iff
#print axioms halts_iff_sterile
#print axioms first_of_divisible

end Antihydra.GenerationExtinction
