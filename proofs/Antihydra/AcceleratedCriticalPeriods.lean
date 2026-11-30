import proofs.Antihydra.AcceleratedCriticalSchedule

namespace Antihydra.AcceleratedCriticalPeriods

open AcceleratedCriticalSchedule AcceleratedDouble AcceleratedTerminalForest
open private relax from proofs.Antihydra.AcceleratedCriticalSchedule
open private count_step from proofs.Antihydra.AcceleratedTerminalContacts

def agrees (m : ℕ) (w : List Bool) (i : ℕ) := decide (block (m*i) m=w)

private def signal (m : ℕ) (w : List Bool) (t : ℕ) :=
  (3^m-2^m)*shifted (m*t)+payload w

private theorem stretch {m s r : ℕ} (hm : 3≤m) {w : List Bool} (len : w.length=m)
    (good : ∀ j<r, agrees m w (s+j)) : 5*(s+r)≤8*s+12 := by
  let A := 2^m
  let B := 3^m
  have ab : A<B := Nat.pow_lt_pow_left (by decide) (by omega)
  have pay : payload w<B := by simpa only [len,B] using payload_bound w
  have trans {j : ℕ} (ok : agrees m w j) : A*signal m w (j+1)=B*signal m w j := by
    have affine := endpoint (m*j) m
    have trace : block (m*j) m=w := of_decide_eq_true ok
    rw [trace,←Nat.mul_succ] at affine
    change A*shifted (m*(j+1))=B*shifted (m*j)+payload w at affine
    change A*((B-A)*shifted (m*(j+1))+payload w)=B*((B-A)*shifted (m*j)+payload w)
    have diff := Nat.sub_add_cancel ab.le
    nlinarith only [congrArg (fun z => (B-A)*z) affine,
      congrArg (fun z => z*payload w) diff]
  have evolve (n : ℕ) (within : n≤r) : A^n*signal m w (s+n)=B^n*signal m w s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have now := trans (good n (by omega))
      rw [show s+(n+1)=s+n+1 by omega,pow_succ,pow_succ]
      calc A^n*A*signal m w (s+n+1)=A^n*(A*signal m w (s+n+1)) := by ring
           _ = _ := by rw [now]; nlinarith only [congrArg (fun z => B*z) (ih (by omega))]
  have eq := evolve r le_rfl
  have co : Nat.Coprime (A^r) (B^r) := ((((by decide : Nat.Coprime 2 3).pow_left m).pow_right m).pow_left r).pow_right r
  have div := co.dvd_of_dvd_mul_left (show A^r∣B^r*signal m w s from ⟨_,eq.symm⟩)
  obtain ⟨low,upper⟩ := OrbitWindow.scaled_bounds (m*s)
  change 7*3^(m*s)≤2^(m*s)*shifted (m*s) at low
  change 2^(m*s)*shifted (m*s)+2^(m*s)≤8*3^(m*s) at upper
  rw [pow_mul,pow_mul] at low upper
  change A^s*shifted (m*s)+A^s≤8*B^s at upper
  have posY : 0<shifted (m*s) := by
    by_contra! hy
    rw [show shifted (m*s)=0 by omega,Nat.mul_zero] at low
    have p : 0<((3:ℕ)^m)^s := by positivity
    omega
  have posS : 0<signal m w s := by
    change 0<(B-A)*shifted (m*s)+payload w
    have := Nat.mul_pos (Nat.sub_pos_of_lt ab) posY
    omega
  have coeff : signal m w s<B*(shifted (m*s)+1) := by
    change (B-A)*_+_<_
    nlinarith only [Nat.mul_le_mul_right (shifted (m*s)) (Nat.sub_le B A),pay]
  have expr : A^(s+r)<8*B^(s+1) := by
    rw [pow_add,pow_succ]
    have le := Nat.le_of_dvd posS div
    have apos : 0<A^s := by dsimp [A]; positivity
    calc A^s*A^r≤A^s*signal m w s := Nat.mul_le_mul_left _ le
         _ < A^s*(B*(shifted (m*s)+1)) := Nat.mul_lt_mul_of_pos_left coeff apos
         _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left B upper]
  have powcomp : (2:ℕ)^(5*m*(s+r)) < 2^(15+8*m*(s+1)) := by
    calc _ = (A^(s+r))^5 := by dsimp [A]; simp only [←pow_mul]; congr 1; ring
         _ < (8*B^(s+1))^5 := Nat.pow_lt_pow_left expr (by decide)
         _ = 8^5*(3^5)^(m*(s+1)) := by
           dsimp [B]; rw [mul_pow]
           apply congrArg (fun z : ℕ => 8^5*z)
           calc ((3^m)^(s+1))^5=(3:ℕ)^((m*(s+1))*5) := by rw [pow_mul,pow_mul]
                _ = 3^(5*(m*(s+1))) := by rw [Nat.mul_comm (m*(s+1)) 5]
                _ = _ := pow_mul _ _ _
         _ ≤ 2^15*(2^8)^(m*(s+1)) := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
         _ = _ := by rw [pow_add,←pow_mul]; congr 2; ring
  have exp := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp powcomp
  by_contra! bad
  have bnd : 8*s+13≤5*(s+r) := by omega
  have prod := Nat.mul_le_mul_left m bnd
  nlinarith only [prod,exp,hm]

/-- All window lengths are in units of the supplied period. The price per
    unmatched copy is independent of that period, which may grow. -/
theorem separated {m : ℕ} (hm : 3≤m) (w : List Bool) (len : w.length=m) (s n : ℕ) :
    let K := charges (agrees m w) s n+1
    (s+n+6)*5^K≤(s+6)*8^K :=
  geometric_budget _ (fun _ _ h => stretch hm len h) s n

/-- Ones in the first word where the second word has a zero. -/
def extra : List Bool → List Bool → ℕ
  | a::v,b::w => (a && !b).toNat+extra v w
  | _,_ => 0

private theorem list_balance {v w : List Bool} (len : v.length=w.length) :
    v.count true+extra w v=w.count true+extra v w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all [extra]
  | cons a v ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      have eq := ih ((by simpa only [List.length_cons,Nat.add_left_inj] using len))
      cases a <;> cases b <;> simp [extra,List.count_cons] at * <;> omega

private theorem identical {v w : List Bool} (len : v.length=w.length)
    (h : extra v w+extra w v=0) : v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      have l : v.length=w.length := (by simpa only [List.length_cons,Nat.add_left_inj] using len)
      cases a <;> cases b <;> simp [extra] at h ⊢ <;> exact ih l (by omega)

def outsideWord (m : ℕ) (w : List Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => outsideWord m w s n+extra (block (m*(s+n)) m) w

private def missing (m : ℕ) (w : List Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => missing m w s n+extra w (block (m*(s+n)) m)

private theorem budget {m : ℕ} (w : List Bool) (len : w.length=m) (s n : ℕ) :
    evens (m*(s+n))+missing m w s n =
      evens (m*s)+n*w.count true+outsideWord m w s n ∧
    charges (agrees m w) s n≤outsideWord m w s n+missing m w s n := by
  induction n with
  | zero => simp [outsideWord,missing,charges]
  | succ n ih =>
    let b := block (m*(s+n)) m
    have l : b.length=w.length := (block_length _ _).trans len.symm
    have bal := list_balance l
    have e := block_count (m*(s+n)) m
    change evens (m*(s+n)+m)=evens (m*(s+n))+b.count true at e
    have price : (if agrees m w (s+n) then 0 else 1)≤extra b w+extra w b := by
      by_cases eq : b=w
      · simp [agrees,show block (m*(s+n)) m=w from eq]
      · have z : extra b w+extra w b≠0 := fun h => eq (identical l h)
        split <;> omega
    rw [show m*(s+(n+1))=m*(s+n)+m by ring,outsideWord,missing,charges,Nat.succ_mul]
    change _+(_+extra w b)=_+(_+extra b w) ∧ _≤(_+extra b w)+(_+extra w b)
    omega

/-- On equal-surplus intervals, for any aligned critical template of
    period 3d, the number of actual ones outside it must grow as the
    ratio of ending to starting block index grows. -/
theorem balanced_period {d : ℕ} (hd : 0<d) (w : List Bool)
    (len : w.length=3*d) (weight : w.count true=d) (s n : ℕ)
    (same : evens (3*d*(s+n))=evens (3*d*s)+n*d) :
    let K := 2*outsideWord (3*d) w s n+1
    (s+n+6)*5^K≤(s+6)*8^K := by
  have bounds := budget w len s n
  rw [weight,same] at bounds
  have base := separated (by omega : 3≤3*d) w len s n
  exact relax base (by omega)

theorem first_period {d T : ℕ} (hd : 0<d) (h : First (3*d*T+1))
    (w : List Bool) (len : w.length=3*d) (weight : w.count true=d) :
    let K := 2*outsideWord (3*d) w 0 T+1
    (T+6)*5^K≤6*8^K := by
  have earlier := h.2 (3*d*T) (by omega)
  have fail := h.1
  rw [count_step] at fail
  have eq : evens (3*d*T)=T*d := by
    have mul : 3*d*T=3*(T*d) := by ring
    omega
  apply (by simpa [eq] using balanced_period hd w len weight 0 T (by simp [eq]; rfl))

/-- An unfinished final copy is allowed. A template with one marked slot in
    each triple satisfies the partial-weight hypothesis at every remainder. -/
theorem surplus_unaligned {d t D : ℕ} (hd : 0<d) (bank : evens (3*t)=t+D)
    (w : List Bool) (len : w.length=3*d) (full : w.count true=d)
    (part : (w.take (3*(t%d))).count true=t%d) :
    let T := t/d
    let R := t%d
    let O := outsideWord (3*d) w 0 T +
      extra (block (3*d*T) (3*R)) (w.take (3*R))
    (T+6)*5^(2*O+1-D)≤6*8^(2*O+1-D) := by
  let T := t/d
  let R := t%d
  let m := 3*d
  let a := block (m*T) (3*R)
  let b := w.take (3*R)
  have split : d*T+R=t := by dsimp [T,R]; have := Nat.mod_add_div t d; omega
  have width : 3*R≤w.length := by dsimp [R]; rw [len]; have := Nat.mod_lt t hd; omega
  have size : a.length=b.length := by
    simp only [a,b,block_length,List.length_take,Nat.min_eq_left width]
  have tailEq := list_balance size
  have c0 : evens 0=0 := rfl
  have start := budget w len 0 T
  rw [Nat.zero_add,Nat.mul_zero,c0,Nat.zero_add,full] at start
  have add := block_count (m*T) (3*R)
  change evens (m*T+3*R)=evens (m*T)+a.count true at add
  have rounds : m*T+3*R=3*t := by dsimp [m]; rw [←split]; ring
  rw [rounds] at add
  have bCount : b.count true=R := part
  have base := separated (by omega : 3≤3*d) w len 0 T
  simp only [Nat.zero_add] at base
  have align : T*d=d*T := Nat.mul_comm _ _
  change (T+6)*5^(2*(outsideWord m w 0 T+extra a b)+1-D)≤6*8^(2*(outsideWord m w 0 T+extra a b)+1-D)
  apply relax base
  change evens (m*T)+missing m w 0 T=T*d+outsideWord m w 0 T ∧
    charges (agrees m w) 0 T≤outsideWord m w 0 T+missing m w 0 T at start
  change charges (agrees m w) 0 T+1≤2*(outsideWord m w 0 T+extra a b)+1-D
  omega

theorem first_unaligned {d t : ℕ} (hd : 0<d) (h : First (3*t+1))
    (w : List Bool) (len : w.length=3*d) (full : w.count true=d)
    (part : (w.take (3*(t%d))).count true=t%d) :
    let T := t/d
    let R := t%d
    let O := outsideWord (3*d) w 0 T+extra (block (3*d*T) (3*R)) (w.take (3*R))
    (T+6)*5^(2*O+1)≤6*8^(2*O+1) := by
  have earlier := h.2 (3*t) (by omega)
  have fail := h.1
  rw [count_step] at fail
  exact surplus_unaligned (D:=0) hd (by omega) w len full part

#print axioms surplus_unaligned
#print axioms first_unaligned
#print axioms separated
#print axioms balanced_period
#print axioms first_period

end Antihydra.AcceleratedCriticalPeriods
