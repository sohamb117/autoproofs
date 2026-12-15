import proofs.Antihydra.GenerationExcursion
import proofs.Antihydra.GenerationLastExitPhase
import proofs.Antihydra.PrefixCertificate
import Mathlib.Data.Nat.Find

namespace Antihydra.GenerationLastExit

open MahlerQuarter GenerationExtinction GenerationExcursion
open private add_steps from proofs.Antihydra.PrefixCertificate
open private no_hit_iff from proofs.Antihydra.GenerationExtinction
open private height_floor from proofs.Antihydra.Proof

/-- Last visit up through N to a queue containing at least w entries. -/
def last (N w : ℕ) : ℕ := Nat.findGreatest (fun s => (w:ℤ)-1≤credit s 8) N

private theorem monotone_count : Monotone evens := by
  apply monotone_nat_of_le_succ
  intro n
  rw [evens_step]
  omega

/-- No round can decrease the credit by more than one. -/
private theorem descent_floor {s t : ℕ} (st : s≤t) :
    credit s 8-(t:ℤ)+(s:ℤ)≤credit t 8 := by
  have h := monotone_count st
  rw [credit_eq_evens,credit_eq_evens]
  omega

private theorem last_le (N w : ℕ) : last N w≤N := Nat.findGreatest_le _

private theorem older {N w t : ℕ} (tN : t≤N) (fit : (w:ℤ)-1≤credit t 8) : t≤last N w :=
  Nat.le_findGreatest tN fit

private theorem low {N w t : ℕ} (before : last N w<t) (ending : t≤N) :
    credit t 8<(w:ℤ)-1 := by
  have h := Nat.findGreatest_is_greatest (P:=fun n => (w:ℤ)-1≤credit n 8) before ending
  omega

/-- Every chosen positive population has a last visit before a failure.
Exactly that population is present, and every nonempty remaining prefix
has strictly fewer than one hit per three rounds. -/
theorem schedule {T N w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (pos : 0<w) (failure : credit N 8= -1) :
    T≤last N w ∧ last N w+w≤N ∧ credit (last N w) 8=(w:ℤ)-1 ∧
    ∀ d, 0<d → d≤N-last N w → 3*(evens (last N w+d)-evens (last N w))<d := by
  let s := last N w
  have sN : s≤N := last_le _ _
  have selected : (w:ℤ)-1≤credit s 8 := Nat.findGreatest_spec (P:=fun i => (w:ℤ)-1≤credit i 8) prior fit
  have before : s<N := by
    by_contra! no
    have eq : s=N := by omega
    rw [eq,failure] at selected
    omega
  have succLow := low (N:=N) (w:=w) (t:=s+1) (show s<s+1 by omega) (by omega)
  have step := descent_floor (s:=s) (t:=s+1) (by omega)
  have exactLevel : credit s 8=(w:ℤ)-1 := by omega
  have floor := descent_floor sN
  refine ⟨older prior fit,?_,exactLevel,?_⟩
  · change s+w≤N
    omega
  · intro d dp cap
    change d≤N-s at cap
    have sd : s+d≤N := by omega
    have h := low (N:=N) (w:=w) (t:=s+d) (show s<s+d by omega) sd
    have cmp := monotone_count (show s≤s+d by omega)
    rw [credit_eq_evens] at exactLevel h
    change 3*(evens (s+d)-evens s)<d
    omega

/-- Last visits to different widths are strictly ordered, with at
least one ordinary round per unit difference. -/
theorem ordered {T N v w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (vp : 0<v) (vw : v<w) (failure : credit N 8= -1) :
    last N w+(w-v)≤last N v := by
  obtain ⟨_,room,exactLevel,_⟩ := schedule prior fit (show 0<w by omega) failure
  have bound := descent_floor (s:=last N w) (t:=last N w+(w-v)) (by omega)
  apply older (by omega)
  omega

/-- Allow the true generation map to start at the last visit. Its
first population is exactly w and its offspring strictly undershoot w. -/
theorem shrinking {T N w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (pos : 0<w) (failure : credit N 8= -1) :
    population (last N w) 0=w ∧ 3*count (last N w) 0<w := by
  obtain ⟨_,room,exactLevel,short⟩ := schedule prior fit pos failure
  let s := last N w
  have eq : edge s=s+w := by
    change credit s 8=(w:ℤ)-1 at exactLevel
    rw [credit_eq_evens] at exactLevel
    unfold edge
    omega
  have h := short w pos (by omega)
  constructor
  · change edge s-s=w
    rw [eq]
    omega
  · change 3*(evens (edge s)-evens s)<w
    rwa [eq]

/-- At every last width at least three, the actual shifted height
is divisible by eight. These starts are distinct by ordered. -/
theorem three_odds {T N w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (large : 3≤w) (failure : credit N 8= -1) : 8∣height (last N w) 8-1 := by
  obtain ⟨_,room,_,short⟩ := schedule prior fit (show 0<w by omega) failure
  let s := last N w
  have h := short 3 (by decide) (by omega)
  have mon := monotone_count (show s≤s+3 by omega)
  have eq : evens (s+3)=evens s := by change 3*(evens (s+3)-evens s)<3 at h; omega
  have v := (no_hit_iff s 3).mp eq
  have hpos : 0<height s 8-1 := by
    have p := (height_floor s).1
    omega
  exact (padicValNat_dvd_iff_le (p:=2) (Nat.ne_of_gt hpos)).mpr v

/-- Four height classes modulo 64 can support a six-round strict decline. -/
def sixMask (x : ℕ) : Prop := x%64=1 ∨ x%64=17 ∨ x%64=33 ∨ x%64=57

theorem six_mask {T N w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 6≤w) (failure : credit N 8= -1) : sixMask (height (last N w) 8) := by
  let s := last N w
  let x := height s 8
  obtain ⟨_,room,level,decline⟩ := schedule prior fit (show 0<w by omega) failure
  have three := three_odds prior fit (show 3≤w by omega) failure
  have p := (height_floor s).1
  change 8∣x-1 at three
  change 8≤x at p
  have res : x%64%8=1 := by omega
  have h := low (N:=N) (w:=w) (t:=s+6) (show s<s+6 by omega) (by dsimp [s];omega)
  rw [(add_steps s 6 8).2] at h
  change credit s 8=(w:ℤ)-1 at level
  have neg : credit 6 x<0 := by change credit 6 (height s 8)<0;omega
  have lift6 := (lift 6 (x%64) (x/64)).2
  norm_num only [Nat.reducePow] at lift6
  rw [Nat.mod_add_div] at lift6
  have small : ∀ z : Fin 64, (z:ℕ)%8=1 → credit 6 z<0 →
      (z:ℕ)=1 ∨ (z:ℕ)=17 ∨ (z:ℕ)=33 ∨ (z:ℕ)=57 := by decide
  exact small ⟨x%64,Nat.mod_lt _ (by decide)⟩ res (by simpa only [←lift6] using neg)

/-- A future halt yields a common terminal time for all the exact-width
obstructions, however late the terminal time might be. -/
theorem failure_after {T : ℕ} (safe : ¬haltedBy T 8) (halt : ∃ n, haltedBy n 8) :
    ∃ N, T<N ∧ credit N 8= -1 := by
  obtain ⟨k,_,pre⟩ := halts_iff_sterile.mp halt
  have sterile := (sterile_iff k).mpr pre
  let N := endpoint (k+1)
  have bank := bank_at_start (k+1)
  rw [sterile,Nat.cast_zero] at bank
  have fail : credit N 8= -1 := by exact bank
  refine ⟨N,?_,fail⟩
  by_contra! e
  exact safe ⟨N,e,by omega⟩

/-- It suffices to defend a single chosen queue width. At every visit
to it, any prefix that regains the initial queue within w rounds rules
out a later first failure, even if intervening steps lose credit. -/
theorem barrier {T w : ℕ} (safe : ¬haltedBy T 8) (fit : (w:ℤ)-1≤credit T 8)
    (pos : 0<w) (returns : ∀ s, T≤s → credit s 8=(w:ℤ)-1 →
        ∃ d, 0<d ∧ d≤w ∧ d≤3*(evens (s+d)-evens s)) : ∀ n, ¬haltedBy n 8 := by
  intro n halt
  obtain ⟨N,TN,failure⟩ := failure_after safe ⟨n,halt⟩
  obtain ⟨start,room,level,short⟩ := schedule TN.le fit pos failure
  obtain ⟨d,dp,dw,regain⟩ := returns (last N w) start level
  have h := short d dp (by omega)
  omega

/-- All prescribed queue widths force genuinely low future real phases on
one common failure trajectory, sampled at their ordered last visits. -/
theorem low_phase {T N w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (pos : 0<w) (failure : credit N 8= -1) :
    MahlerOrbit.f (last N w)<8/57+(2/3:ℝ)^w := by
  obtain ⟨_,room,_,h⟩ := schedule prior fit pos failure
  exact GenerationLastExitPhase.phase_bound fun d dp dw => h d dp (by omega)

/-- A lower bound on the exact phase restricted to one chosen credit
level is sufficient to rule out extinction, without estimates elsewhere. -/
theorem phase_barrier {T w : ℕ} (safe : ¬haltedBy T 8) (fit : (w:ℤ)-1≤credit T 8)
    (pos : 0<w) (bound : ∀ s, T≤s → credit s 8=(w:ℤ)-1 →
       8/57+(2/3:ℝ)^w≤MahlerOrbit.f s) : ∀ n, ¬haltedBy n 8 := by
  intro n halt
  obtain ⟨N,TN,failure⟩ := failure_after safe ⟨n,halt⟩
  obtain ⟨start,_,level,_⟩ := schedule TN.le fit pos failure
  exact not_lt_of_ge (bound _ start level) (low_phase TN.le fit pos failure)

/-- On the full terminal suffix the length is exactly 3m+w for its m
hits. This removes the positive finite-horizon correction entirely
as soon as the chosen width is at least five. -/
theorem sharp_phase {T N w : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 5≤w) (failure : credit N 8= -1) : MahlerOrbit.f (last N w)<8/57 := by
  obtain ⟨_,room,level,decline⟩ := schedule prior fit (show 0<w by omega) failure
  let s := last N w
  let L := N-s
  let m := GenerationDrift.hits s L
  have endTime : s+L=N := by dsimp [L,s]; omega
  have cnt := monotone_count (show s≤N by dsimp [s];omega)
  have shape : L=3*m+w := by
    rw [credit_eq_evens] at level failure
    change 3*(evens s:ℤ)-(s:ℤ)=(w:ℤ)-1 at level
    dsimp [m,GenerationDrift.hits]
    rw [endTime]
    dsimp [L]
    omega
  have phase := GenerationLastExitPhase.prefix_mass (s:=s) (L:=L) decline
  change MahlerOrbit.f s-(2/3:ℝ)^L*MahlerOrbit.f (s+L)≤
    (8/57:ℝ)*(1-(2/3:ℝ)^(3*m)) at phase
  rw [endTime,shape,pow_add] at phase
  have powBound := pow_le_pow_of_le_one (by norm_num : 0≤(2/3:ℝ))
    (by norm_num : (2/3:ℝ)≤1) wide
  have wsmall : (2/3:ℝ)^w<8/57 := powBound.trans_lt (by norm_num)
  have fsmall := (f_bounds N).2
  have p : (0:ℝ)<(2/3:ℝ)^(3*m) := by positivity
  have q : (0:ℝ)<(2/3:ℝ)^w := by positivity
  have small := mul_lt_mul_of_pos_left (lt_of_lt_of_le
    (mul_lt_mul_of_pos_left fsmall q) (show (2/3:ℝ)^w*1≤8/57 by simpa using wsmall.le)) p
  change MahlerOrbit.f s<8/57
  linarith only [phase,small]

/-- A three-bit residue condition at visits to a single given queue
width also suffices to protect the seed forever. -/
theorem residue_barrier {T w : ℕ} (safe : ¬haltedBy T 8) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 3≤w) (avoid : ∀ s, T≤s → credit s 8=(w:ℤ)-1 → ¬8∣height s 8-1) :
    ∀ n, ¬haltedBy n 8 := by
  intro n halt
  obtain ⟨N,TN,failure⟩ := failure_after safe ⟨n,halt⟩
  obtain ⟨start,_,level,_⟩ := schedule TN.le fit (show 0<w by omega) failure
  exact avoid _ start level (three_odds TN.le fit wide failure)

theorem six_barrier {T w : ℕ} (safe : ¬haltedBy T 8) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 6≤w) (avoid : ∀ s, T≤s → credit s 8=(w:ℤ)-1 → ¬sixMask (height s 8)) :
    ∀ n, ¬haltedBy n 8 := by
  intro n halt
  obtain ⟨N,TN,failure⟩ := failure_after safe ⟨n,halt⟩
  obtain ⟨start,_,level,_⟩ := schedule TN.le fit (show 0<w by omega) failure
  exact avoid _ start level (six_mask TN.le fit wide failure)

/-- The same rational threshold works at any one chosen width ≥5. -/
theorem sharp_barrier {T w : ℕ} (safe : ¬haltedBy T 8) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 5≤w) (bound : ∀ s, T≤s → credit s 8=(w:ℤ)-1 → 8/57≤MahlerOrbit.f s) :
    ∀ n, ¬haltedBy n 8 := by
  intro n halt
  obtain ⟨N,TN,failure⟩ := failure_after safe ⟨n,halt⟩
  obtain ⟨start,_,level,_⟩ := schedule TN.le fit (show 0<w by omega) failure
  exact not_lt_of_ge (bound _ start level) (sharp_phase TN.le fit wide failure)

/-- One common hypothetical future halt forces every one of these 522581
distinct widths to have its own last exit and low-phase visit. The
checkpoint assumptions are already proven for the true seed by SeedMillion. -/
theorem million_simultaneous (halt : ∃ n, haltedBy n 8) :
    ∃ N, 1048576<N ∧ ∀ w, 5≤w → w≤522585 →
      1048576≤last N w ∧ last N w+w≤N ∧ credit (last N w) 8=(w:ℤ)-1 ∧
      population (last N w) 0=w ∧ 3*count (last N w) 0<w ∧
      8∣height (last N w) 8-1 ∧ MahlerOrbit.f (last N w)<8/57 := by
  obtain ⟨N,TN,failure⟩ := failure_after SeedMillion.summary.1 halt
  refine ⟨N,TN,?_⟩
  intro w wide cap
  have fit : (w:ℤ)-1≤credit 1048576 8 := by rw [SeedMillion.summary.2];omega
  obtain ⟨start,room,level,_⟩ := schedule TN.le fit (show 0<w by omega) failure
  obtain ⟨width,offspring⟩ := shrinking TN.le fit (show 0<w by omega) failure
  exact ⟨start,room,level,width,offspring,three_odds TN.le fit (by omega) failure,
    sharp_phase TN.le fit wide failure⟩

/-- These 510 prescribed widths force disjoint 1024-round intervals,
each with at most 341 even heights and with every prefix strictly losing
credit. The windows may be separated by arbitrarily many other rounds. -/
theorem million_grid (halt : ∃ n, haltedBy n 8) :
    ∃ N, 1048576<N ∧
      (∀ j, 1≤j → j≤510 →
        let s := last N (1024*j)
        1048576≤s ∧ s+1024≤N ∧ credit s 8=(1024*j:ℕ)-1 ∧
          evens (s+1024)-evens s≤341 ∧
          ∀ d, 0<d → d≤1024 → 3*(evens (s+d)-evens s)<d) ∧
      ∀ j k, 1≤j → j<k → k≤510 → last N (1024*k)+1024≤last N (1024*j) := by
  obtain ⟨N,TN,failure⟩ := failure_after SeedMillion.summary.1 halt
  have fit (j : ℕ) (cap : j≤510) : ((1024*j:ℕ):ℤ)-1≤credit 1048576 8 := by
    rw [SeedMillion.summary.2]
    omega
  refine ⟨N,TN,?_,?_⟩
  · intro j pos cap
    obtain ⟨start,room,level,decline⟩ := schedule TN.le (fit j cap) (show 0<1024*j by omega) failure
    have h := decline 1024 (by decide) (by omega)
    exact ⟨start,by omega,level,by omega,fun d dp dl => decline d dp (by omega)⟩
  · intro j k jp lt cap
    have sep := ordered TN.le (fit k cap) (show 0<1024*j by omega) (show 1024*j<1024*k by omega) failure
    omega

/-- An actual solvent visit can pass both necessary filters at once.
The queue has width 26 at round 35 and has regained it by round 50. -/
theorem recovery : credit 35 8=25 ∧ height 35 8%64=33 ∧
    MahlerOrbit.f 35<8/57 ∧ credit 50 8=25 := by
  refine ⟨by decide,by decide,?_,by decide⟩
  have nohits : evens 40=evens 35 := by decide
  have decline (d : ℕ) (pos : 0<d) (cap : d≤5) :
      3*(evens (35+d)-evens 35)<d := by
    have mon := monotone_count (show 35+d≤40 by omega)
    omega
  have mass := GenerationLastExitPhase.prefix_mass decline
  have count0 : GenerationDrift.hits 35 5=0 := by decide
  rw [count0] at mass
  norm_num at mass
  linarith only [mass,(f_bounds 40).2]

#print axioms recovery
#print axioms six_barrier
#print axioms six_mask
#print axioms million_grid
#print axioms sharp_phase
#print axioms residue_barrier
#print axioms sharp_barrier
#print axioms million_simultaneous
#print axioms low_phase
#print axioms phase_barrier
#print axioms schedule
#print axioms ordered
#print axioms shrinking
#print axioms three_odds
#print axioms barrier

end Antihydra.GenerationLastExit
