import proofs.Antihydra.ConsecutiveWidthLoss

namespace Antihydra.LossChainRecovery

open AcceleratedReturn AcceleratedTerminalPlateau GenerationLastExit ConsecutiveWidthLoss
open private first_three neutral_run track from proofs.Antihydra.ClockedWidthRecovery
open private order_at_entry order_eq_iff_residue from proofs.Antihydra.AcceleratedTerminalPlateau
open private add_steps from proofs.Antihydra.PrefixCertificate
open private low from proofs.Antihydra.GenerationLastExit

private theorem block_floor {k r q : ℕ} (val : padicValNat 2 (57*k+1)=3*r)
    (part : 57*k+1=8^r*q) {i : ℕ} (le : i≤4+3*r) :
    -4 ≤ credit i (8*k+1) := by
  obtain ⟨initial,land,early⟩ := first_three k
  by_cases small : i≤3
  · have := early i small
    omega
  by_cases endOfBlock : i=4+3*r
  · rw [endOfBlock,(loss val part).1]
  have ord : order (27*k)=3*r := (order_at_entry k).trans val
  have mid := (neutral_run (27*k) r (by omega)).2 (i-3) (by omega)
  rw [←show 3+(i-3)=i by omega,(add_steps 3 (i-3) (8*k+1)).2,initial,land]
  omega

/-- Exactly m consecutive four-credit losses, starting at height x, taking t
    ordinary rounds and finishing at height z. Each entry uses its actual valuation. -/
inductive Chain (x : ℕ) : ℕ → ℕ → ℕ → Prop
  | empty : Chain x 0 0 x
  | block {m t k r q : ℕ} (before : Chain x m t (8*k+1))
      (val : padicValNat 2 (57*k+1)=3*r) (part : 57*k+1=8^r*q) :
      Chain x (m+1) (t+(4+3*r)) (height (4+3*r) (8*k+1))

private theorem ledger {x m t z : ℕ} (h : Chain x m t z) :
    height t x=z ∧ credit t x= -4*(m:ℤ) ∧ ∀ i≤t, -4*(m:ℤ)≤credit i x := by
  induction h with
  | empty => simp [height,credit]
  | @block m t k r q before val part ih =>
    obtain ⟨heightEnd,creditEnd,safe⟩ := ih
    constructor
    · rw [(add_steps t (4+3*r) x).1,heightEnd]
    constructor
    · rw [(add_steps t (4+3*r) x).2,heightEnd,creditEnd,(loss val part).1]
      push_cast
      ring
    · intro i le
      by_cases old : i≤t
      · have := safe i old
        push_cast
        omega
      have tail := block_floor val part (i:=i-t) (by omega)
      rw [←show t+(i-t)=i by omega,(add_steps t (i-t) x).2,heightEnd,creditEnd]
      push_cast
      omega

/-- The 2-adic order of the original terminal height counts how many
    immediately following even heights are available for repayment. -/
theorem terminal_order {k r q : ℕ} (val : padicValNat 2 (57*k+1)=3*r)
    (part : 57*k+1=8^r*q) :
    1+padicValNat 2 (height (4+3*r) (8*k+1)) =
      padicValNat 2 (27^(r+1)*q+11) := by
  let z := height (4+3*r) (8*k+1)
  have pos : 0<z := by dsimp [z]; rw [track]; omega
  have e := (loss val part).2
  change 38*(z-1)+27=27^(r+1)*q at e
  have signal : 27^(r+1)*q+11=38*z := by omega
  rw [signal,padicValNat.mul (by decide : 38≠0) pos.ne']
  have v : padicValNat 2 38=1 := (order_eq_iff_residue (by decide)).mpr (by decide)
  rw [v]

private theorem full_gain {z d : ℕ} (divides : 2^d∣z) :
    ∀ i≤d, credit i z=2*(i:ℤ) := by
  intro i le
  obtain ⟨b,h⟩ := dvd_trans (pow_dvd_pow 2 le) divides
  have zero (n : ℕ) : height n 0=0 ∧ credit n 0=2*(n:ℤ) := by
    induction n with
    | zero => simp [height,credit]
    | succ n ih => simp [height,credit,ih.1,ih.2];ring
  have eq := (lift i 0 b).2
  simpa only [Nat.zero_add,←h,(zero i).2] using eq

/-- A final odd quotient can repay the entire preceding chain. The bound on
    the temporary debt depends on the number of losses, with no restriction
    on the number of rounds spent in their neutral triples. -/
theorem repayment {x m t k r q : ℕ} (before : Chain x m t (8*k+1))
    (val : padicValNat 2 (57*k+1)=3*r) (part : 57*k+1=8^r*q)
    (enough : 2*(m+1)+1≤padicValNat 2 (27^(r+1)*q+11)) :
    let d := t+(4+3*r)+2*(m+1)
    credit d x=0 ∧ ∀ i≤d, -4*((m+1:ℕ):ℤ)≤credit i x := by
  let z := height (4+3*r) (8*k+1)
  let n := t+(4+3*r)
  obtain ⟨endHeight,endCredit,safe⟩ := ledger (before.block val part)
  change height n x=z at endHeight
  change credit n x= -4*((m+1:ℕ):ℤ) at endCredit
  have pos : 0<z := by dsimp [z];rw [track];omega
  have v := terminal_order val part
  change 1+padicValNat 2 z=_ at v
  have div : 2^(2*(m+1))∣z := (padicValNat_dvd_iff_le (p:=2) pos.ne').mpr (by omega)
  change credit (n+2*(m+1)) x=0 ∧ ∀ i≤n+2*(m+1), _
  constructor
  · rw [(add_steps n (2*(m+1)) x).2,endHeight,endCredit,full_gain div _ le_rfl]
    push_cast
    ring
  · intro i lim
    by_cases old : i≤n
    · exact safe i old
    rw [←show n+(i-n)=i by omega,(add_steps n (i-n) x).2,endHeight,endCredit,
        full_gain div _ (by omega)]
    omega

/-- Applied at a genuine last exit, the condition is impossible even when
    the recovery time would fall beyond the unknown failure date. -/
theorem last_exit {T N w m t k r q : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (room : 4*(m+1)<w) (failure : credit N 8= -1)
    (before : Chain (height (last N w) 8) m t (8*k+1))
    (val : padicValNat 2 (57*k+1)=3*r) (part : 57*k+1=8^r*q) :
    padicValNat 2 (27^(r+1)*q+11)<2*(m+1)+1 := by
  by_contra! high
  let s := last N w
  let d := t+(4+3*r)+2*(m+1)
  obtain ⟨gain,safe⟩ := repayment before val part high
  change credit d (height s 8)=0 at gain
  obtain ⟨_,space,level,_⟩ := schedule prior fit (show 0<w by omega) failure
  change credit s 8=(w:ℤ)-1 at level
  by_cases early : s+d≤N
  · have later := low (N:=N) (w:=w) (t:=s+d) (by dsimp [s,d];omega) early
    rw [(add_steps s d 8).2,gain,level] at later
    omega
  · have bound := safe (N-s) (by change N-s≤d;omega)
    change -4*((m+1:ℕ):ℤ)≤credit (N-s) (height s 8) at bound
    have endTime : s+(N-s)=N := by change last N w+(N-last N w)=N;omega
    have shift := (add_steps s (N-s) 8).2
    rw [endTime,failure,level] at shift
    omega

/-- A last exit with one loss must miss a fixed congruence of its odd
    quotient, regardless of the duration of its neutral triples. -/
theorem first_loss_residue {T N w k r q : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 5≤w) (failure : credit N 8= -1) (entry : height (last N w) 8=8*k+1)
    (val : padicValNat 2 (57*k+1)=3*r) (part : 57*k+1=8^r*q) :
    ¬ 8 ∣ 27^(r+1)*q+11 := by
  have start : Chain (height (last N w) 8) 0 0 (8*k+1) := by rw [entry];exact Chain.empty
  have bound := last_exit prior fit (m:=0) (by omega) failure start val part
  intro dv
  have lo : 3≤padicValNat 2 (27^(r+1)*q+11) :=
    (padicValNat_dvd_iff_le (p:=2) (by positivity : 27^(r+1)*q+11≠0)).mp dv
  omega

private theorem power_residue (r : ℕ) :
    27^(r+1)%8 = if r%2=0 then 3 else 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have e : (r+1)%2=1 := by omega
      simp [h,e]
    · have e : (r+1)%2=0 := by omega
      simp [h,e]

/-- The forbidden residue of q is seven at even r and five at odd r. -/
theorem first_quotient {T N w k r q : ℕ} (prior : T≤N) (fit : (w:ℤ)-1≤credit T 8)
    (wide : 5≤w) (failure : credit N 8= -1) (entry : height (last N w) 8=8*k+1)
    (val : padicValNat 2 (57*k+1)=3*r) (part : 57*k+1=8^r*q) :
    q%8 ≠ (if r%2=0 then 7 else 5) := by
  intro bad
  apply first_loss_residue prior fit wide failure entry val part
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,power_residue,bad]
  split_ifs <;> decide

private theorem same_prefix {x p d L : ℕ} (res : x%2^L=p) (le : d≤L) :
    credit d x=credit d p := by
  have eq : x=p+2^d*(2^(L-d)*(x/2^L)) := by
    rw [←Nat.mul_assoc,←pow_add,show d+(L-d)=L by omega,←res,Nat.mod_add_div]
  conv_lhs => rw [eq]
  exact (lift d p _).2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem seed_residue : height 3060 8%2^15=8825 := by decide +kernel

/-- Actual two-block repayment: a seven-round and a four-round loss, then
    four even heights, return to the entry credit at round 3075. -/
theorem seed_repayment :
    credit 3067 8=credit 3060 8-4 ∧ credit 3071 8=credit 3060 8-8 ∧
    credit 3075 8=credit 3060 8 := by
  have step (d : ℕ) (le : d≤15) :
      credit (3060+d) 8=credit 3060 8+credit d 8825 :=
    (add_steps 3060 d 8).2.trans (congrArg (credit 3060 8+·) (same_prefix seed_residue le))
  have a : credit 7 8825= -4 := by decide
  have b : credit 11 8825= -8 := by decide
  have c : credit 15 8825=0 := by decide
  have aa := step 7 (by decide)
  have bb := step 11 (by decide)
  have cc := step 15 le_rfl
  rw [a] at aa
  rw [b] at bb
  rw [c,add_zero] at cc
  exact ⟨aa,bb,cc⟩

#print axioms first_quotient
#print axioms first_loss_residue
#print axioms seed_repayment
#print axioms terminal_order
#print axioms repayment
#print axioms last_exit

end Antihydra.LossChainRecovery
