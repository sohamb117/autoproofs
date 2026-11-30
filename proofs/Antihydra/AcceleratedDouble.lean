import proofs.Antihydra.AcceleratedEnvelope
import proofs.Antihydra.AcceleratedFoldDigits

namespace Antihydra.AcceleratedDouble

open Finset AcceleratedFold AcceleratedFoldReduce AcceleratedFoldDigits OrbitWindow
open private height_floor from proofs.Antihydra.Proof

def shifted (s : ℕ) := height s 8-1

/-- Count occurrences at the two ordinary positions with the same index
    modulo half the block length. -/
def profile (s d : ℕ) (i : Fin d) := digit (s+i)+digit (s+d+i)

private theorem bit_le (i : ℕ) : digit i ≤ 1 := by unfold digit; cases (height i 8%2==0) <;> decide

theorem profile_le_two (s d : ℕ) (i : Fin d) : profile s d i ≤ 2 := by
  unfold profile
  have := bit_le (s+i)
  have := bit_le (s+d+i)
  omega

private theorem window_count (s d : ℕ) :
    evens (s+d)=evens s+∑ i ∈ range d, digit (s+i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [←Nat.add_assoc,evens,ih,sum_range_succ]
    unfold digit
    split <;> simp_all [Nat.add_assoc]

theorem profile_count (s d : ℕ) :
    evens (s+2*d) = evens s + total (profile s d) := by
  rw [show s+2*d=s+d+d by omega,window_count (s+d) d,window_count s d]
  simp only [total,profile,sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => digit (s+i)) d,
    Fin.sum_univ_eq_sum_range (fun i => digit (s+d+i)) d]
  omega

private theorem value_half (s d : ℕ) :
    (∑ i : Fin d, digit (s+i)*weight d i) = AcceleratedSuffix.recent s d := by
  rw [Fin.sum_univ_eq_sum_range (fun i => digit (s+i)*weight d i) d]
  unfold AcceleratedSuffix.recent weight
  apply sum_congr rfl
  intro i hi
  ring

theorem profile_value (s d : ℕ) :
    value (profile s d)=AcceleratedSuffix.recent s d+AcceleratedSuffix.recent (s+d) d := by
  simp only [value,profile,Nat.add_mul,sum_add_distrib,value_half]

private theorem shifted_monotone : Monotone shifted := by
  apply monotone_nat_of_le_succ
  intro s
  unfold shifted
  rw [height]
  omega

/-- The exact lift above the folded modulus records the middle height. -/
theorem endpoint_identity (s d : ℕ) :
    2^d*(shifted (s+2*d)-shifted s) =
      modulus d*(shifted s+shifted (s+d)) + value (profile s d) := by
  have h₁ := AcceleratedSuffix.recent_affine s d
  have h₂ := AcceleratedSuffix.recent_affine (s+d) d
  change 2^d*shifted (s+d)=3^d*shifted s+_ at h₁
  change 2^d*shifted (s+d+d)=3^d*shifted (s+d)+_ at h₂
  rw [show s+2*d=s+d+d by omega,profile_value,modulus,Nat.mul_sub,Nat.sub_mul]
  have c := Nat.pow_le_pow_left (by decide : 2≤3) d
  have b := Nat.mul_le_mul_left (2^d) (shifted_monotone (show s≤s+d+d by omega))
  have a := Nat.mul_le_mul_right (shifted s+shifted (s+d)) c
  rw [Nat.mul_add,Nat.mul_add] at a ⊢
  omega

def endpointResidue (s d : ℕ) := 2^d*(shifted (s+2*d)-shifted s)

theorem profile_congruence (s d : ℕ) :
    Nat.ModEq (modulus d) (value (profile s d)) (endpointResidue s d) := by
  unfold endpointResidue
  rw [endpoint_identity]
  unfold Nat.ModEq
  simp

/-- At a low-density double block some pair is unoccupied; this singles
    out the representative with at least one zero. -/
theorem low_count_has_zero {s d : ℕ} (low : evens (s+2*d)<evens s+d) :
    ∃ i : Fin d, profile s d i=0 := by
  by_contra! all
  have bound := Finset.sum_le_sum (s:=univ) (fun i _ =>
    (show 1≤profile s d i by have := all i; omega))
  have tot : d≤total (profile s d) := by simpa [total] using bound
  have exact := profile_count s d
  omega

/-- The actual folded count differs from the minimal residue count by the
    common minimum of the two-bit buckets, multiplied by their number. -/
theorem count_lifts {s d : ℕ} (hd : 0<d) :
    ∃ m ≤ 2, evens (s+2*d)=evens s+digitSum d (endpointResidue s d)+d*m ∧
      (∀ i, m≤profile s d i) ∧ ∃ i, profile s d i=m := by
  letI : NeZero d := ⟨by omega⟩
  let f := profile s d
  obtain ⟨j,_,small⟩ := exists_min_image (univ : Finset (Fin d)) f univ_nonempty
  let m := f j
  let g (i : Fin d) := f i-m
  have minimal (i : Fin d) : m ≤ f i := small i (mem_univ i)
  have shift (i : Fin d) : f i=g i+m := by dsimp [g]; have := minimal i; omega
  have norm : Normalized g := ⟨fun i => (Nat.sub_le _ _).trans (profile_le_two s d i),j,Nat.sub_self _⟩
  have valueShift : value f=value g+m*modulus d := by
    unfold value
    rw [←weight_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [shift i,Nat.add_mul]
  have cong : Nat.ModEq (modulus d) (value g) (value f) := by
    rw [valueShift]; simp [Nat.ModEq]
  have dig := digitSum_eq hd norm (cong.trans (profile_congruence s d))
  have sums : total f=total g+d*m := by
    unfold total
    calc ∑ i, f i = ∑ i, (g i+m) := sum_congr rfl fun i _ => shift i
         _ = _ := by simp [sum_add_distrib]
  have exact := profile_count s d
  change evens (s+2*d)=evens s+total f at exact
  refine ⟨m,profile_le_two s d j,by omega,minimal,j,rfl⟩

theorem count_lower_bound {s d : ℕ} (hd : 0<d) :
    evens s+digitSum d (endpointResidue s d) ≤ evens (s+2*d) := by
  obtain ⟨_,_,h,_⟩ := count_lifts (s:=s) hd
  omega

theorem low_count_exact {s d : ℕ} (hd : 0<d) (low : evens (s+2*d)<evens s+d) :
    evens (s+2*d)=evens s+digitSum d (endpointResidue s d) := by
  obtain ⟨m,_,eq,mn,_⟩ := count_lifts (s:=s) hd
  obtain ⟨i,hi⟩ := low_count_has_zero low
  have z : m=0 := by have := mn i; omega
  simpa [z] using eq

private theorem advance (s d : ℕ) : AcceleratedReturn.Z^[d] (shifted s)=shifted (s+d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold shifted AcceleratedReturn.Z
    rw [←Nat.add_assoc,height]
    have := (height_floor (s+d)).1
    omega

/-- The ordinary height at the midpoint is recoverable by a single
    integer division from the terminal height. -/
theorem midpoint (s d : ℕ) :
    2^d*shifted (s+2*d)/3^d=shifted (s+d) := by
  have h := AcceleratedEnvelope.local_band (shifted (s+d)) d
  rw [advance, show s+d+d=s+2*d by omega] at h
  apply Nat.div_eq_of_lt_le
  · simpa only [Nat.mul_comm] using h.1
  · rw [Nat.mul_comm (shifted (s+d)+1) (3^d)]
    have p : 0<2^d := by positivity
    omega

/-- The exact ordinary weighted sum of the paired digits, computed from
    the two endpoint heights and the window length only. -/
def lifted (u z d : ℕ) := 2^d*(z-u)-modulus d*(u+2^d*z/3^d)

theorem exact_lift (s d : ℕ) :
    lifted (shifted s) (shifted (s+2*d)) d = value (profile s d) := by
  rw [lifted,midpoint,endpoint_identity,Nat.add_sub_cancel_left]

/-- Exact count in an arbitrarily placed double window, computed by
    ternary divisions of the single lift determined by its endpoints. -/
theorem decode_endpoints (s d : ℕ) :
    AcceleratedFoldDecode.decode d (lifted (shifted s) (shifted (s+2*d)) d) =
      some (evens (s+2*d)-evens s) := by
  rw [exact_lift,AcceleratedFoldDecode.decode_value _ (profile_le_two s d),profile_count,
    Nat.add_sub_cancel_left]

/-- All integer endpoints in an anchor interval either fail to decode or
    meet the proposed count. The test uses no later ordinary parity bits. -/
def intervalTest (u d L width minCount : ℕ) : Bool :=
  (List.range width).all fun j =>
    match AcceleratedFoldDecode.decode d (lifted u (L+j) d) with
    | none => true
    | some n => decide (minCount≤n)

theorem count_from_interval {s d L width minCount : ℕ}
    (lo : L≤shifted (s+2*d)) (hi : shifted (s+2*d)<L+width)
    (test : intervalTest (shifted s) d L width minCount) :
    evens s+minCount ≤ evens (s+2*d) := by
  let j := shifted (s+2*d)-L
  have off : L+j=shifted (s+2*d) := by dsimp [j]; omega
  have witness := List.all_eq_true.mp test j (List.mem_range.mpr (by dsimp [j]; omega))
  rw [off,decode_endpoints] at witness
  have h : minCount ≤ evens (s+2*d)-evens s := by simpa using witness
  have grow : evens s ≤ evens (s+2*d) := by rw [profile_count]; omega
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- At time 82 the known seed height implies five further evens by time
    94, by checking 129 possible terminal heights. -/
theorem seed82_five : evens 82+5 ≤ evens 94 := by
  have h := AcceleratedEnvelope.local_band (shifted 82) 12
  rw [advance] at h
  have anchor : shifted 82=2163398561964369 := by decide
  rw [anchor] at h
  change 3^12*2163398561964369 ≤ 2^12*shifted 94 ∧
    2^12*shifted 94+2^12 ≤ 3^12*(2163398561964369+1) at h
  norm_num at h
  have test : intervalTest (shifted 0) 47 280693040812721247 129 46 = true := by decide
  have got := count_from_interval (s:=0) (d:=47) (L:=280693040812721247) (width:=129)
    (minCount:=46) (by change _ ≤ shifted 94; omega) (by change shifted 94 < _; omega) test
  have earlier : evens 82=41 := by decide
  change 0+46 ≤ evens 94 at got
  omega

/-- The small digit sum at d=12 shows why the correction in count_lifts
    matters even for the actual seed. -/
theorem seed_twenty_four : evens 24=14 ∧ digitSum 12 (endpointResidue 0 12)=2 := by decide

theorem seed_sixty_four : evens 64=33 ∧ digitSum 32 (endpointResidue 0 32)=33 := by decide

#print axioms count_lifts
#print axioms low_count_exact
#print axioms decode_endpoints
#print axioms seed82_five
#print axioms seed_twenty_four
#print axioms seed_sixty_four

end Antihydra.AcceleratedDouble
