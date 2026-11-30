import proofs.Antihydra.AcceleratedTerminalContacts

namespace Antihydra.AcceleratedCriticalSchedule

open AcceleratedDouble AcceleratedTerminalContacts
open private count_step step from proofs.Antihydra.AcceleratedTerminalContacts
open private shift_step from proofs.Antihydra.Proof

abbrev Schedule := ℕ → Fin 3

def bit (t j : ℕ) := shifted (3*t+j)%2
def mass (t : ℕ) := bit t 0+bit t 1+bit t 2
def picked (q : Schedule) (t : ℕ) := bit t (q t).val
def offset (j : Fin 3) : ℕ := ![9,6,4] j
def signal (q : Schedule) (t : ℕ) := 19*shifted (3*t)+offset (q t)

def clean (q : Schedule) (t : ℕ) : Bool :=
  decide ((picked q t=1 ∧ mass t=1) ∧ q t=q (t+1))

def cuts (q : Schedule) : ℕ → ℕ
  | 0 => 0
  | t+1 => cuts q t+(if clean q t then 0 else 1)

def outside (q : Schedule) : ℕ → ℕ
  | 0 => 0
  | t+1 => outside q t+(mass t-picked q t)

def missed (q : Schedule) : ℕ → ℕ
  | 0 => 0
  | t+1 => missed q t+(1-picked q t)

def switches (q : Schedule) : ℕ → ℕ
  | 0 => 0
  | t+1 => switches q t+(if q t=q (t+1) then 0 else 1)

private theorem picked_bounds (q : Schedule) (t : ℕ) :
    picked q t≤1 ∧ picked q t≤mass t := by
  have h := (q t).isLt
  rcases (by omega : (q t).val=0 ∨ (q t).val=1 ∨ (q t).val=2) with e|e|e <;>
    simp only [picked,mass,e,bit] <;> omega

private theorem triple (t : ℕ) : evens (3*(t+1))=evens (3*t)+mass t := by
  rw [show 3*(t+1)=((3*t+1)+1)+1 by omega,count_step,count_step,count_step]
  unfold mass bit
  simp only [Nat.add_zero]
  omega

private theorem balance (q : Schedule) (T : ℕ) :
    evens (3*T)+missed q T=T+outside q T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [triple,missed,outside]
    have b := picked_bounds q t
    omega

private theorem cut_price (q : Schedule) (t : ℕ) :
    (if clean q t then 0 else 1) ≤ (mass t-picked q t)+(1-picked q t)+
      (if q t=q (t+1) then 0 else 1) := by
  have h := picked_bounds q t
  by_cases hp : picked q t=1 <;> by_cases hm : mass t=1 <;>
    by_cases hs : q t=q (t+1) <;> simp [clean,hp,hm,hs] <;> omega

theorem cuts_between (q : Schedule) (s n : ℕ) :
    cuts q (s+n)+outside q s+missed q s+switches q s ≤
    cuts q s+outside q (s+n)+missed q (s+n)+switches q (s+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,cuts,outside,missed,switches]
    have localPrice := cut_price q (s+n)
    omega

theorem cuts_le (q : Schedule) (T : ℕ) :
    cuts q T≤outside q T+missed q T+switches q T := by
  simpa [cuts,outside,missed,switches] using cuts_between q 0 T

private theorem transfer {q : Schedule} {t : ℕ} (good : clean q t) :
    8*signal q (t+1)=27*signal q t := by
  obtain ⟨⟨hp,hm⟩,hs⟩ : (picked q t=1 ∧ mass t=1) ∧ q t=q (t+1) := by
    simpa [clean] using good
  simp only [signal,←hs,show 3*(t+1)=((3*t+1)+1)+1 by omega,step]
  simp only [mass,picked,bit] at hp hm
  simp only [Nat.add_zero,show 3*t+2=(3*t+1)+1 by omega,step] at hm
  have h := (q t).isLt
  rcases (by omega : (q t).val=0 ∨ (q t).val=1 ∨ (q t).val=2) with e|e|e
  all_goals
    first | rw [show q t=0 from Fin.ext e] | rw [show q t=1 from Fin.ext e] | rw [show q t=2 from Fin.ext e]
    simp only [e,Nat.add_zero,show 3*t+2=(3*t+1)+1 by omega,step] at hp
    simp only [show offset 0=9 by decide,show offset 1=6 by decide,show offset 2=4 by decide]
    unfold AcceleratedReturn.Z at *
    omega

private theorem times {q : Schedule} {s r : ℕ} (good : ∀ j<r, clean q (s+j)) :
    8^r*signal q (s+r)=27^r*signal q s := by
  induction r with
  | zero => simp
  | succ r ih =>
    have before := ih (fun j hj => good j (by omega))
    have now := transfer (good r (by omega))
    rw [show s+(r+1)=(s+r)+1 by omega,pow_succ,pow_succ]
    calc 8^r*8*signal q (s+r+1)=8^r*(8*signal q (s+r+1)) := by ring
         _ = _ := by rw [now]; nlinarith only [before]

/-- A clean stretch of r whole blocks from block s has an explicit bound
    determined by the actual seed height, uniformly over the schedule. -/
theorem stretch {q : Schedule} {s r : ℕ} (good : ∀ j<r, clean q (s+j)) :
    8^(s+r)<152*27^s ∧ 5*(s+r)≤8*s+12 := by
  have order := times good
  have cp : Nat.Coprime (8^r) (27^r) := ((by decide : Nat.Coprime 8 27).pow_left r).pow_right r
  have div : 8^r∣signal q s := cp.dvd_of_dvd_mul_left ⟨_,order.symm⟩
  have bounds : ∀ j : Fin 3, 0<offset j ∧ offset j≤9 := by decide
  have o := bounds (q s)
  have pos : 0<signal q s := by unfold signal; omega
  have le := Nat.le_of_dvd pos div
  have heightBound := (OrbitWindow.scaled_bounds (3*s)).2
  change 2^(3*s)*shifted (3*s)+2^(3*s)≤8*3^(3*s) at heightBound
  rw [pow_mul,pow_mul] at heightBound
  change 8^s*shifted (3*s)+8^s≤8*27^s at heightBound
  have p : 0<(8:ℕ)^s := by positivity
  have upper : 8^s*signal q s<152*27^s := by
    unfold signal
    have mul := Nat.mul_le_mul_left (8^s) o.2
    nlinarith only [heightBound,p,mul]
  have first : 8^(s+r)<152*27^s := by
    rw [pow_add]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ le) upper
  refine ⟨first,?_⟩
  have power : 8^(5*(s+r))<8^(13+8*s) := by
    calc 8^(5*(s+r))=(8^(s+r))^5 := by rw [Nat.mul_comm,pow_mul]
         _ < (152*27^s)^5 := Nat.pow_lt_pow_left first (by decide)
         _ = 152^5*(27^5)^s := by rw [mul_pow,←pow_mul,←pow_mul]; ring_nf
         _ ≤ 8^13*(8^8)^s := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) s)
         _ = 8^(13+8*s) := by rw [pow_add,pow_mul]
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<(8:ℕ))).mp power
  omega

private def start (q : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => s
  | t+1 => if q (s+t) then start q s t else s+t+1

def charges (q : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => charges q s t+(if q (s+t) then 0 else 1)

private theorem tail (q : ℕ → Bool) (s n : ℕ) :
    start q s n≤s+n ∧ ∀ j, start q s n≤j → j<s+n → q j := by
  induction n with
  | zero => simp [start]; intros; omega
  | succ n ih =>
    by_cases h : q (s+n)
    · simp only [start,h,if_true]
      refine ⟨by omega,fun j lo hi => ?_⟩
      by_cases eq : j=s+n
      · simpa only [eq] using h
      · exact ih.2 j lo (by omega)
    · have endpoint : start q s (n+1)=s+n+1 := by simp [start,h]
      rw [endpoint]; constructor <;> intros <;> omega

private theorem extent (q : ℕ → Bool) (bound : ∀ s r, (∀ j<r, q (s+j)) → 5*(s+r)≤8*s+12) (s n : ℕ) : 5*(s+n)≤8*start q s n+12 := by
  obtain ⟨le,good⟩ := tail q s n
  have estimate := bound (start q s n) (s+n-start q s n)
    (fun j hj => good _ (by omega) (by omega))
  omega

private theorem last_budget (q : ℕ → Bool) (bound : ∀ s r, (∀ j<r, q (s+j)) → 5*(s+r)≤8*s+12) (s n : ℕ) :
    (start q s n+6)*5^(charges q s n)≤(s+6)*8^(charges q s n) := by
  induction n with
  | zero => simp [start,charges]
  | succ n ih =>
    by_cases h : q (s+n)
    · simpa [start,charges,h] using ih
    · have time := extent q bound s n
      have edge : (s+n+1+6)*5≤8*(start q s n+6) := by omega
      simp [start,charges,h,pow_succ]
      nlinarith only [Nat.mul_le_mul_right (5^(charges q s n)) edge,ih]

/-- Charge a cut whenever a family of matching intervals ends. -/
theorem geometric_budget (q : ℕ → Bool) (bound : ∀ s r, (∀ j<r, q (s+j)) → 5*(s+r)≤8*s+12)
    (s n : ℕ) : (s+n+6)*5^(charges q s n+1)≤(s+6)*8^(charges q s n+1) := by
  have time := extent q bound s n
  have edge : (s+n+6)*5≤8*(start q s n+6) := by omega
  have ih := last_budget q bound s n
  rw [pow_succ,pow_succ]
  nlinarith only [Nat.mul_le_mul_right (5^(charges q s n)) edge,ih]

private theorem cuts_add (q : Schedule) (s n : ℕ) : cuts q (s+n)=cuts q s+charges (clean q) s n := by
  induction n with
  | zero => simp [charges]
  | succ n ih => rw [←Nat.add_assoc,cuts,charges,ih]; omega

/-- The charge bound holds on every portion of the actual orbit. -/
theorem schedule_between (q : Schedule) (s n : ℕ) :
    let K := cuts q (s+n)-cuts q s+1
    (s+n+6)*5^K≤(s+6)*8^K := by
  rw [cuts_add,Nat.add_sub_cancel_left]
  exact geometric_budget (clean q) (fun _ _ h => (stretch h).2) s n

theorem schedule_bound (q : Schedule) (T : ℕ) :
    (T+6)*5^(cuts q T+1)≤6*8^(cuts q T+1) := by
  simpa [cuts] using schedule_between q 0 T

private theorem relax {X Y a b : ℕ} (h : X*5^a≤Y*8^a) (le : a≤b) :
    X*5^b≤Y*8^b := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) n)

/-- Between equal-surplus endpoints the number of missed chosen positions
    equals the number of hits outside them, in every adaptive schedule. -/
theorem equal_surplus {s n : ℕ} (same : evens (3*(s+n))=evens (3*s)+n) (q : Schedule) :
    let K := 2*(outside q (s+n)-outside q s)+(switches q (s+n)-switches q s)+1
    (s+n+6)*5^K ≤ (s+6)*8^K := by
  have a := balance q s
  have b := balance q (s+n)
  have cost := cuts_between q s n
  exact relax (schedule_between q s n) (by omega)

/-- At a first failing round 3T+1, one predicted position per three rounds
    can be chosen even in hindsight and changed between blocks. Earning hits
    outside that schedule and changes between phases must pay this bound. -/
theorem first_schedule {T : ℕ} (h : AcceleratedTerminalForest.First (3*T+1)) (q : Schedule) :
    (T+6)*5^(2*outside q T+switches q T+1)≤6*8^(2*outside q T+switches q T+1) := by
  have before := h.2 (3*T) (by omega)
  have failed := h.1
  rw [count_step] at failed
  have eq : evens (3*T)=T := by omega
  have bal := balance q T
  have cost := cuts_le q T
  exact relax (schedule_bound q T) (by omega)

/-- A block with surplus one has one fewer missed chosen position than
    off-schedule hits, before any test of the height. -/
theorem at_surplus_one {t : ℕ} (bank : evens (3*t)=t+1) (q : Schedule) :
    (t+6)*5^(2*outside q t+switches q t)≤6*8^(2*outside q t+switches q t) := by
  have bal := balance q t
  rw [bank] at bal
  have cost := cuts_le q t
  exact relax (schedule_bound q t) (by omega)

theorem descent_schedule {t k : ℕ} (d : Descent t k) (q : Schedule) :
    (t+6)*5^(2*outside q t+switches q t)≤6*8^(2*outside q t+switches q t) :=
  at_surplus_one d.1 q

#print axioms equal_surplus
#print axioms descent_schedule
#print axioms stretch
#print axioms schedule_bound
#print axioms first_schedule

end Antihydra.AcceleratedCriticalSchedule
