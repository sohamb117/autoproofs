import proofs.Antihydra.MahlerTernaryGate

namespace Antihydra.MahlerFiniteGate

open MahlerOrbit MahlerQuarter HaltingResidual MahlerTernaryGate
open private bit_real from proofs.Antihydra.MahlerQuarter
open private credit_step from proofs.Antihydra.HaltingResidual

/-- The exact rational lower approximation given by L parity digits. -/
def digitSum (t : ℕ) : ℕ → ℚ
  | 0 => 0
  | L+1 => (evenBit t:ℚ)/3+(2/3:ℚ)*digitSum (t+1) L

def finiteGate (t : ℕ) : ℚ := (2/3:ℚ)^(evenBit t)*(3/2:ℚ)^(credit t 8)*
  digitSum t ((credit t 8).toNat+7)

private theorem nonnegative (t L : ℕ) : 0≤digitSum t L := by
  induction L generalizing t with
  | zero => simp [digitSum]
  | succ L ih =>
    simp only [digitSum]
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (ih _))

private theorem prefix_error (t L : ℕ) :
    f t=(digitSum t L:ℝ)+(2/3:ℝ)^L*f (t+L) := by
  induction L generalizing t with
  | zero => simp [digitSum]
  | succ L ih =>
    have d := bit_real t
    have tail := ih (t+1)
    rw [show t+1+L=t+(L+1) by omega] at tail
    simp only [digitSum,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_mul,pow_succ]
    linarith

private theorem gate_below (t : ℕ) : (finiteGate t:ℝ)<gate t := by
  let L := (credit t 8).toNat+7
  have tail := (f_bounds (t+L)).1
  have powpos : 0<(2/3:ℝ)^L := by positivity
  have eq := prefix_error t L
  have lt : (digitSum t L:ℝ)<f t := by linarith [mul_pos powpos tail]
  have M : 0<(2/3:ℝ)^(evenBit t)*(3/2:ℝ)^(credit t 8) := by positivity
  unfold finiteGate gate weight
  push_cast
  rw [←mul_assoc]
  exact mul_lt_mul_of_pos_left lt M

private theorem paid_descent {t c : ℕ} (bank : credit t 8=c)
    (low : (3/2:ℚ)^c*digitSum t (c+7)≤4/9) :
    credit (t+c) 8=0 ∧ digitSum (t+c) 7≤4/9 := by
  induction c generalizing t with
  | zero => simpa using And.intro bank low
  | succ c ih =>
    have lo := nonnegative (t+1) (c+7)
    rw [show c+1+7=(c+7)+1 by omega,digitSum] at low
    have hpow : (3/2:ℚ)≤(3/2:ℚ)^(c+1) := by
      simpa using pow_le_pow_right₀ (show (1:ℚ)≤3/2 by norm_num) (show 1≤c+1 by omega)
    rcases bit_cases t with z|o
    · rw [z,Nat.cast_zero,zero_div,zero_add,pow_succ] at low
      have next : (3/2:ℚ)^c*digitSum (t+1) (c+7)≤4/9 := by linarith
      have cn : credit (t+1) 8=c := by
        rw [credit_step,z,bank]
        push_cast
        omega
      simpa only [show t+1+c=t+(c+1) by omega] using ih cn next
    · rw [o,Nat.cast_one] at low
      have extra : 0≤(3/2:ℚ)^(c+1)*((2/3)*digitSum (t+1) (c+7)) :=
        mul_nonneg (by positivity) (mul_nonneg (by norm_num) lo)
      linarith

private theorem zero_seven {u : ℕ} (bank : credit u 8=0) (low : digitSum u 7≤4/9) :
    credit (u+1) 8 = -1 ∨ credit (u+4) 8 = -1 ∨ credit (u+7) 8 = -1 := by
  have sum : 729*evenBit u+486*evenBit (u+1)+324*evenBit (u+2)+216*evenBit (u+3)+
      144*evenBit (u+4)+96*evenBit (u+5)+64*evenBit (u+6)≤972 := by
    norm_num [digitSum,Nat.add_assoc] at low
    have rat : 729*(evenBit u:ℚ)+486*(evenBit (u+1):ℚ)+324*(evenBit (u+2):ℚ)+
        216*(evenBit (u+3):ℚ)+144*(evenBit (u+4):ℚ)+96*(evenBit (u+5):ℚ)+
        64*(evenBit (u+6):ℚ)≤972 := by linarith
    exact_mod_cast rat
  have bits (i : ℕ) := credit_step (u+i)
  have h0 := bits 0
  have h1 := bits 1
  have h2 := bits 2
  have h3 := bits 3
  have h4 := bits 4
  have h5 := bits 5
  have h6 := bits 6
  simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
  rcases bit_cases u with z|o
  · left
    simp only [z,if_neg (by decide : ¬(0:ℕ)=1),bank] at h0
    omega
  · have z1 : evenBit (u+1)=0 := by omega
    have z2 : evenBit (u+2)=0 := by omega
    simp only [o,z1,z2,if_pos,if_neg (by decide : ¬(0:ℕ)=1),bank] at h0 h1 h2
    rcases bit_cases (u+3) with z3|o3
    · right; left
      simp only [z3,if_neg (by decide : ¬(0:ℕ)=1)] at h3
      omega
    · have z4 : evenBit (u+4)=0 := by omega
      have z5 : evenBit (u+5)=0 := by omega
      have z6 : evenBit (u+6)=0 := by omega
      simp only [o3,z4,z5,z6,if_pos,if_neg (by decide : ¬(0:ℕ)=1)] at h3 h4 h5 h6
      right; right; omega

/-- A rational crossing produces failure by the end of its finite window. -/
theorem deadline {t : ℕ} (phase : t%3=1) (low : finiteGate t≤4/9) :
    haltedBy (t+(credit t 8).toNat+7) 8 := by
  by_cases bad : credit t 8<0
  · exact ⟨t,by omega,bad⟩
  · let c := (credit t 8).toNat
    have bank : credit t 8=c := by dsimp [c]; omega
    have form := credit_eq_evens t
    have two : 2≤c := by omega
    change (2/3:ℚ)^(evenBit t)*(3/2:ℚ)^(credit t 8)*digitSum t (c+7)≤4/9 at low
    rw [bank,zpow_natCast] at low
    rcases bit_cases t with z|o
    · rw [z,pow_zero,one_mul] at low
      obtain ⟨at0,bound⟩ := paid_descent bank low
      rcases zero_seven at0 bound with h|h|h
      · exact ⟨t+c+1,by dsimp [c]; omega,by omega⟩
      · exact ⟨t+c+4,by dsimp [c]; omega,by omega⟩
      · exact ⟨t+c+7,le_rfl,by omega⟩
    · rw [o,pow_one] at low
      have w : (9/4:ℚ)≤(3/2:ℚ)^c := calc
        (9/4:ℚ)=(3/2:ℚ)^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) two
      have p : 1/3≤digitSum t (c+7) := by
        rw [show c+7=(c+6)+1 by omega,digitSum,o,Nat.cast_one]
        linarith [nonnegative (t+1) (c+6)]
      have mul := mul_le_mul w p (by norm_num : (0:ℚ)≤1/3) (by positivity)
      linarith

/-- The seven-digit rational guard gives the same exact existence test. -/
theorem halts_iff_finite_gate : (∃ n, haltedBy n 8) ↔
    ∃ t, t%3=1 ∧ finiteGate t≤4/9 := by
  constructor
  · intro halt
    obtain ⟨t,phase,cross⟩ := (halts_iff_gate (le_refl (4/9:ℝ)) (by norm_num)).mp halt
    have strict := (gate_below t).trans_le cross
    refine ⟨t,phase,?_⟩
    rw [←Rat.cast_le (K:=ℝ)]
    push_cast
    exact strict.le
  · rintro ⟨t,phase,low⟩
    exact ⟨_,deadline phase low⟩

#print axioms deadline
#print axioms halts_iff_finite_gate

end Antihydra.MahlerFiniteGate
