import proofs.Antihydra.AcceleratedCredit

namespace Antihydra.AcceleratedEnvelope

open AcceleratedReturn AcceleratedOrbit AcceleratedCredit

private theorem z_step (u : ℕ) : 2 * Z u = 3*u + u%2 := by unfold Z; omega

/-- Width of the ordinary orbit above any known anchor, in integer units. -/
theorem local_band (u d : ℕ) :
    3^d*u ≤ 2^d*(Z^[d] u) ∧ 2^d*(Z^[d] u)+2^d ≤ 3^d*(u+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let v := Z^[d] u
    have bit : v%2 ≤ 1 := by omega
    have bitBound : 2^d*(v%2) ≤ 2^d := by simpa using Nat.mul_le_mul_left (2^d) bit
    have evo : 2^(d+1)*(Z v)=3*(2^d*v)+2^d*(v%2) := by
      rw [pow_succ,Nat.mul_assoc,z_step]; ring
    rw [Function.iterate_succ_apply']
    change 3^(d+1)*u ≤ 2^(d+1)*Z v ∧ 2^(d+1)*Z v+2^(d+1) ≤ 3^(d+1)*(u+1)
    rw [evo,pow_succ,pow_succ]
    change 3^d*u ≤ 2^d*v ∧ 2^d*v+2^d ≤ 3^d*(u+1) at ih
    constructor <;> nlinarith only [ih.1,ih.2,bitBound,Nat.zero_le (2^d*(v%2))]

def lower (u d : ℕ) : ℕ := 3^(d+1)*u+2^d
def width (d : ℕ) : ℕ := 3^(d+1)

theorem local_numerator (u d : ℕ) :
    lower u d ≤ 2^d*(3*(Z^[d] u)+1) ∧ 2^d*(3*(Z^[d] u)+1) < lower u d+width d := by
  have band := local_band u d
  have p : 0<2^d := by positivity
  unfold lower width
  rw [pow_succ]
  have e : 2^d*(3*(Z^[d] u)+1) = 3*(2^d*(Z^[d] u))+2^d := by ring
  rw [e]
  constructor <;> nlinarith only [band.1,band.2,p]

/-- The interval for the scaled next numerator contains no multiple of the
    power of two that would cross this proposed cumulative cap. -/
def clears (u d cap : ℕ) : Bool :=
  (lower u d-1)/2^(cap+1) == (lower u d+width d-1)/2^(cap+1)

def stage (u j prior next : ℕ) : Bool :=
  (List.range (prior+1)).all fun d => decide (d<j) || clears u d next

/-- Only the starting height and a list of cumulative caps are used. -/
def accepts (u j prior : ℕ) : List ℕ → Bool
  | [] => true
  | next::rest => stage u j prior next && accepts u (j+1) next rest

theorem clears_bounds {u d cap : ℕ} (h : clears u d cap = true) :
    d+depth (Z^[d] u) ≤ cap := by
  have eq : (lower u d-1)/2^(cap+1)=(lower u d+width d-1)/2^(cap+1) := by
    simpa only [clears,beq_iff_eq] using h
  have band := local_numerator u d
  by_contra! late
  have div : 2^(cap+1) ∣ 2^d*(3*(Z^[d] u)+1) := by
    apply (pow_dvd_pow 2 (by omega : cap+1≤d+depth (Z^[d] u))).trans
    rw [pow_add,factor (Z^[d] u),←Nat.mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨q,hq⟩ := div
  rw [hq] at band
  have pos : 0<2^(cap+1) := by positivity
  have lowerPos : 0<lower u d := by unfold lower; positivity
  have bot : (lower u d-1)/2^(cap+1)<q :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; omega)
  have top : q ≤ (lower u d+width d-1)/2^(cap+1) :=
    (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; omega)
  omega

theorem cap_from_stage {u j prior next d : ℕ} (cert : stage u j prior next)
    (lo : j≤d) (hi : d≤prior) : d+depth (Z^[d] u) ≤ next := by
  have every := List.all_eq_true.mp cert d (List.mem_range.mpr (by omega))
  have skip : ¬d<j := by omega
  have ok : clears u d next = true := by simpa [skip] using every
  exact clears_bounds ok

theorem true_offset {k j d : ℕ} (eq : elapsed (k+j)=elapsed k+d) :
    Z^[d] (oddValue k)=oddValue (k+j) := by
  rw [←at_return,←Function.iterate_add_apply, Nat.add_comm d,←eq,at_return]

/-- Every listed cap holds simultaneously for the corresponding later return. -/
theorem certified_caps {k j prior : ℕ} (caps : List ℕ)
    (cert : accepts (oddValue k) j prior caps)
    (start : ∃ d, j≤d ∧ d≤prior ∧ elapsed (k+j)=elapsed k+d) :
    ∀ i : Fin caps.length, elapsed (k+j+i.val+1) ≤ elapsed k+caps[i] := by
  induction caps generalizing j prior with
  | nil => intro i; exact i.elim0
  | cons cap rest ih =>
    obtain ⟨d,lo,hi,eq⟩ := start
    obtain ⟨this,more⟩ : stage (oddValue k) j prior cap = true ∧ accepts (oddValue k) (j+1) cap rest = true := by simpa [accepts] using cert
    have limit := cap_from_stage this lo hi
    rw [true_offset eq] at limit
    change d+gap (k+j) ≤ cap at limit
    have anchored : elapsed (k+j+1)=elapsed k+(d+gap (k+j)) := by
      rw [elapsed_succ,eq]; omega
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using (show elapsed (k+j+1) ≤ elapsed k+cap by omega)
    · have step : ∃ d', j+1≤d' ∧ d'≤cap ∧ elapsed (k+(j+1))=elapsed k+d' :=
        ⟨d+gap (k+j),by have := gap_pos (k+j); omega,limit,by simpa [Nat.add_assoc] using anchored⟩
      have later := ih more step i
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using later

/-- Any interval wider than the testing modulus necessarily contains a
    multiple, independently of the anchor. -/
theorem clears_requires_width {u d cap : ℕ} (h : clears u d cap = true) :
    width d < 2^(cap+1) := by
  have eq : (lower u d-1)/2^(cap+1)=(lower u d+width d-1)/2^(cap+1) := by
    simpa only [clears,beq_iff_eq] using h
  have lo : 0<lower u d := by unfold lower; positivity
  have positive : 0<2^(cap+1) := by positivity
  by_contra! big
  have inc : (lower u d-1+2^(cap+1))/2^(cap+1) ≤ (lower u d+width d-1)/2^(cap+1) :=
    Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right _ positive] at inc
  omega

/-- An equivalent single-residue test exposes the exact width cost. -/
theorem clears_iff_remainder (u d cap : ℕ) :
    clears u d cap = true ↔ (lower u d-1)%2^(cap+1)+width d < 2^(cap+1) := by
  let M := 2^(cap+1)
  let x := lower u d-1
  have lo : 0<lower u d := by unfold lower; positivity
  have pos : 0<M := by dsimp [M]; positivity
  have eq : lower u d+width d-1=x+width d := by dsimp [x]; omega
  simp only [clears,beq_iff_eq,eq]
  change x/M=(x+width d)/M ↔ x%M+width d < M
  have p := Nat.mod_add_div x M
  have monotone : x/M≤(x+width d)/M := Nat.div_le_div_right (by omega)
  have bound : (x+width d)/M < x/M+1 ↔ x%M+width d<M := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/M) M]
    omega
  omega

private def anchorResidue (d cap : ℕ) (u : Fin (2^(cap+1))) : Fin (2^(cap+1)) :=
  ⟨(3^(d+1)*u.val+(2^d-1))%2^(cap+1),Nat.mod_lt _ (by positivity)⟩

private theorem anchorResidue_injective (d cap : ℕ) : Function.Injective (anchorResidue d cap) := by
  intro u v eq
  have cong : Nat.ModEq (2^(cap+1)) (3^(d+1)*u.val+(2^d-1)) (3^(d+1)*v.val+(2^d-1)) :=
    congrArg Fin.val eq
  have mult := Nat.ModEq.add_right_cancel' _ cong
  have cp : Nat.Coprime (2^(cap+1)) (3^(d+1)) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have reduced := mult.cancel_left_div_gcd (by positivity)
  rw [cp.gcd_eq_one,Nat.div_one] at reduced
  exact Fin.ext (reduced.eq_of_lt_of_lt u.isLt v.isLt)

private noncomputable def anchorPerm (d cap : ℕ) : Equiv.Perm (Fin (2^(cap+1))) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (anchorResidue_injective d cap))

/-- Among all initial height classes modulo the cap modulus, the exact
    number accepted by this one interval is the modulus minus its width
    (with subtraction truncated at zero). -/
theorem clearing_classes (d cap : ℕ) :
    Fintype.card {u : Fin (2^(cap+1)) // clears u d cap = true} = 2^(cap+1)-width d := by
  let M := 2^(cap+1)
  let w := width d
  have clear (u : Fin M) : clears u d cap = true ↔ (anchorPerm d cap u).val<M-w := by
    rw [clears_iff_remainder]
    change (lower u d-1)%M+w<M ↔ (3^(d+1)*u.val+(2^d-1))%M<M-w
    have pos : 0<2^d := by positivity
    have sh : lower u d-1=3^(d+1)*u.val+(2^d-1) := by unfold lower; omega
    rw [sh]
    omega
  let initial := Equiv.subtypeEquiv (anchorPerm d cap) (q:=fun v => v.val<M-w) clear
  let trim : {v : Fin M // v.val<M-w} ≃ Fin (M-w) :=
    { toFun := fun v => ⟨v.val.val,v.property⟩
      invFun := fun t => ⟨⟨t.val,lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩,t.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr (initial.trans trim)).trans (Fintype.card_fin _)

theorem stage_requires_growth {u j prior next : ℕ} (reachable : j ≤ prior)
    (ok : stage u j prior next) : 3^(prior+1) < 2^(next+1) := by
  have e := List.all_eq_true.mp ok prior (List.mem_range.mpr (by omega))
  have skip : ¬prior<j := by omega
  apply clears_requires_width (u:=u)
  simpa [skip] using e

/-- The anchor-only interval cannot indefinitely advance a linear cap:
    once the prior cap is five, an increment of three is too small. -/
theorem no_three_step_cap {u j prior next : ℕ} (reachable : j≤prior) (large : 5≤prior)
    (small : next≤prior+3) : stage u j prior next = false := by
  by_contra! h
  have ok : stage u j prior next = true := by cases eq : stage u j prior next <;> simp_all
  have need := stage_requires_growth reachable ok
  have wide (n : ℕ) (hn : 5≤n) : 2^(n+4) ≤ 3^(n+1) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      calc 2^(n+1+4) = 2^(n+4)*2 := by rw [show n+1+4=n+4+1 by omega,pow_succ]
           _ ≤ 3^(n+1)*2 := Nat.mul_le_mul_right _ ih
           _ ≤ 3^(n+1)*3 := by omega
           _ = 3^(n+1+1) := (pow_succ _ _).symm
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : next+1≤prior+4)
  exact (Nat.not_lt.mpr (bound.trans (wide prior large))) need

private theorem evens_monotone : Monotone evens :=
  monotone_nat_of_le_succ fun n => by rw [evens]; omega

/-- Each target return inequality controls all three ordinary sample
    prefixes through 3k+3. -/
theorem return_le_iff (k n : ℕ) : elapsed k ≤ n ↔ k < evens (n+1) := by
  have counted := block_count k 1 (gap_pos k)
  rw [evens_at_return] at counted
  constructor
  · intro h
    have hm := evens_monotone (show elapsed k+1≤n+1 by omega)
    omega
  · intro h
    by_contra! late
    have hm := evens_monotone (show n+1≤elapsed k by omega)
    rw [evens_at_return] at hm
    omega

theorem three_prefixes {k n : ℕ} (safe : elapsed k≤3*k) (lo : 3*k<n)
    (hi : n≤3*k+3) : n≤3*evens n := by
  have h := (return_le_iff k (3*k)).mp safe
  have later := evens_monotone (show 3*k+1≤n by omega)
  omega

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem seed64_height : oddValue 64=613079749618061737336977 := by
  have h := actual_value 64
  rw [elapsed_sixty_four] at h
  have hv : height 130 8 = 613079749618061737336978 := by decide
  omega

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
/-- Seven later return caps checked from the anchor alone. -/
theorem seed64_block (i : Fin 7) :
    elapsed (64+↑i+1) ≤ 130+([2,5,9,17,28,46,75]:List ℕ)[i] := by
  have cert : accepts (oddValue 64) 0 0 [2,5,9,17,28,46,75] := by rw [seed64_height]; decide
  have h := certified_caps [2,5,9,17,28,46,75] cert ⟨0,by decide,by decide,by simp⟩ i
  simpa [elapsed_sixty_four] using h

/-- The seven caps, together with the single known anchor time, certify
    the following whole ordinary interval without inspecting later states. -/
theorem seed64_window {n : ℕ} (lo : 193≤n) (hi : n≤216) : n≤3*evens n := by
  let j := (n-193)/3
  have hj : j<8 := by dsimp [j]; omega
  have budget : elapsed (64+j)≤3*(64+j) := by
    cases hjcase : j with
    | zero => rw [Nat.add_zero,elapsed_sixty_four]; decide
    | succ i =>
      have ii : i<7 := by omega
      have cap := seed64_block (⟨i,ii⟩ : Fin 7)
      have all : ∀ t : Fin 7, 130+([2,5,9,17,28,46,75]:List ℕ)[t] ≤ 3*(64+(t.val+1)) := by decide
      have val := all ⟨i,ii⟩
      simpa only [Nat.add_assoc] using cap.trans val
  apply three_prefixes budget <;> dsimp [j] <;> omega

#print axioms certified_caps
#print axioms clears_requires_width
#print axioms clearing_classes
#print axioms no_three_step_cap
#print axioms seed64_block
#print axioms seed64_window

end Antihydra.AcceleratedEnvelope
