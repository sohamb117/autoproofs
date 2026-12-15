import proofs.Antihydra.AcceleratedCredit
import Mathlib.Data.Nat.ModEq

namespace Antihydra.AcceleratedSuffix

open AcceleratedOrbit AcceleratedCredit Finset

/-- The contribution of the last m ordinary digits, counted from time p. -/
def recent (p m : ℕ) : ℕ :=
  ∑ i ∈ range m, 2^i*3^(m-1-i)*OrbitWindow.digit (p+i)

theorem recent_affine (p m : ℕ) :
    2^m*(height (p+m) 8-1) = 3^m*(height p 8-1)+recent p m := by
  have weight : OrbitWindow.weightSum p m = 2^p*recent p m := by
    unfold recent OrbitWindow.weightSum
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [pow_add]
    ring
  have h := OrbitWindow.scaled_window p m
  rw [weight,OrbitWindow.scaled,OrbitWindow.scaled,pow_add] at h
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^p)
  calc _ = 2^p*2^m*(height (p+m) 8-1) := by ring
       _ = _ := h
       _ = _ := by ring

/-- A possible positive quotient at a crossing. Its range uses the seed-7
    growth band; its congruence uses only m terminal ordinary digits. -/
structure Candidate (k m b q : ℕ) : Prop where
  pos : 0<q
  lower : 7*3^(elapsed k+1)+2^(elapsed k) ≤ 2^(3*k+4)*q
  upper : 2^(3*k+4)*q < 8*3^(elapsed k+1)+2^(elapsed k)
  residue : Nat.ModEq (3^(m+1)) (2^(m+(3*k-elapsed k+4))*q) (3*b+2^m)

theorem crossing_candidate {k p m : ℕ} (safe : elapsed k ≤ 3*k)
    (time : p+m=elapsed k) (cross : 3*(k+1)<elapsed (k+1)) :
    ∃ q, Candidate k m (recent p m) q := by
  let s := 3*k-elapsed k+4
  obtain ⟨q,hq⟩ := (next_crossing_iff safe).mp cross
  change 3*oddValue k+1=2^s*q at hq
  have hp : 0<q := by
    by_contra! h
    rw [show q=0 by omega,Nat.mul_zero] at hq
    omega
  have aff := recent_affine p m
  rw [time,actual_value,Nat.add_sub_cancel] at aff
  have powers : elapsed k+s=3*k+4 := by dsimp [s]; omega
  have scaled : 2^(3*k+4)*q = 3*(2^(elapsed k)*oddValue k)+2^(elapsed k) := by
    rw [←powers,pow_add,Nat.mul_assoc,←hq]
    ring
  have h := return_band k
  refine ⟨q,⟨hp,?_,?_,?_⟩⟩
  · rw [scaled,pow_succ]; omega
  · rw [scaled,pow_succ]; omega
  · change Nat.ModEq (3^(m+1)) (2^(m+s)*q) (3*recent p m+2^m)
    have eq : 2^(m+s)*q = 3^(m+1)*(height p 8-1)+(3*recent p m+2^m) := by
      rw [pow_add,Nat.mul_assoc,←hq,pow_succ]
      nlinarith only [aff]
    rw [eq]
    unfold Nat.ModEq
    simp

theorem safe_of_no_candidate {k p m : ℕ} (safe : elapsed k ≤ 3*k)
    (time : p+m=elapsed k) (exclude : ∀ q, ¬Candidate k m (recent p m) q) :
    elapsed (k+1) ≤ 3*(k+1) := by
  by_contra! cross
  obtain ⟨q,hq⟩ := crossing_candidate safe time cross
  exact exclude q hq

private theorem cancel_two {x y m t : ℕ} (h : Nat.ModEq (3^m) (2^t*x) (2^t*y)) :
    Nat.ModEq (3^m) x y := by
  have cp : Nat.Coprime (3^m) (2^t) := ((by decide : Nat.Coprime 3 2).pow_left m).pow_right t
  have result := h.cancel_left_div_gcd (by positivity)
  simpa only [cp.gcd_eq_one,Nat.div_one] using result

/-- The range and the suffix residue together admit at most one failure
    quotient once their explicit widths meet. -/
theorem candidate_unique {k m b u v : ℕ}
    (narrow : 3^(elapsed k+1) ≤ 2^(3*k+4)*3^(m+1))
    (left : Candidate k m b u) (right : Candidate k m b v) : u=v := by
  have same := cancel_two (left.residue.trans right.residue.symm)
  have force {x y : ℕ} (hx : Candidate k m b x) (hy : Candidate k m b y)
      (cong : Nat.ModEq (3^(m+1)) x y) : ¬x<y := by
    intro lt
    have apart := Nat.mul_le_mul_left (2^(3*k+4)) (cong.add_le_of_lt lt)
    rw [Nat.mul_add] at apart
    have lo := hx.lower
    have hi := hy.upper
    omega
  have first := force left right same
  have second := force right left same.symm
  omega

/-- Nine returns per recent ordinary bit suffice for uniqueness when the
    cumulative elapsed time at that checkpoint is at most two per return
    plus two. -/
theorem ninth_checkpoint_unique {j b u v : ℕ} (mean : elapsed (9*j) ≤ 18*j+2)
    (left : Candidate (9*j) j b u) (right : Candidate (9*j) j b v) : u=v := by
  apply candidate_unique _ left right
  have bound := Nat.pow_le_pow_left (by decide : 3^18 ≤ 2^27*3) j
  calc 3^(elapsed (9*j)+1) ≤ 3^(18*j+2+1) :=
         Nat.pow_le_pow_right (by decide) (by omega)
       _ = (3^18)^j*27 := by rw [pow_succ,pow_add,pow_mul]; ring
       _ ≤ (2^27*3)^j*27 := Nat.mul_le_mul_right _ bound
       _ ≤ 2^(3*(9*j)+4)*3^(j+1) := by
         rw [mul_pow,←pow_mul,pow_add (2:ℕ) (3*(9*j)) 4,pow_succ (3:ℕ) j,
           show 3*(9*j)=27*j by omega]
         nlinarith only [show 0≤2^(27*j)*3^j by positivity]

private theorem width_of_two_fifths {T m : ℕ} (enough : 2*T ≤ 5*m) :
    3^(T+1) ≤ 2^T*3^(m+1) := by
  have small := Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^5 * 3^2) T
  have tail := Nat.pow_le_pow_right (by decide : 0<3) enough
  have le : 3^T ≤ 2^T*3^m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    simp only [mul_pow,←pow_mul] at small ⊢
    rw [Nat.mul_comm T 5,Nat.mul_comm m 5]
    exact small.trans (Nat.mul_le_mul_left _ tail)
  rw [pow_succ,pow_succ,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right 3 le

/-- Once the final two fifths of ordinary digits are available, the quotient
    test becomes necessary and sufficient at every safe seed-7 return. -/
theorem crossing_iff_candidate {k p m : ℕ} (safe : elapsed k ≤ 3*k)
    (time : p+m=elapsed k) (enough : 2*elapsed k ≤ 5*m) :
    3*(k+1)<elapsed (k+1) ↔ ∃ q, Candidate k m (recent p m) q := by
  refine ⟨crossing_candidate safe time,?_⟩
  rintro ⟨q,can⟩
  let T := elapsed k
  let s := 3*k-T+4
  have exps : T+s=3*k+4 := by dsimp [T,s]; omega
  have aff := recent_affine p m
  rw [time,actual_value,Nat.add_sub_cancel] at aff
  have eq : 2^m*(3*oddValue k+1) = 3^(m+1)*(height p 8-1)+(3*recent p m+2^m) := by
    rw [pow_succ]
    nlinarith only [aff]
  have actual : Nat.ModEq (3^(m+1)) (2^m*(3*oddValue k+1)) (3*recent p m+2^m) := by
    rw [eq]; unfold Nat.ModEq; simp
  have cr := can.residue
  change Nat.ModEq (3^(m+1)) (2^(m+s)*q) _ at cr
  rw [pow_add (2:ℕ) m s,Nat.mul_assoc] at cr
  have same := cancel_two (actual.trans cr.symm)
  have band := return_band k
  change 7*3^T ≤ 2^T*oddValue k ∧ 2^T*oddValue k<8*3^T at band
  let A := 7*3^(T+1)+2^T
  let W := 3^(T+1)
  have factor : 2^T*(3*oddValue k+1)=3*(2^T*oddValue k)+2^T := by ring
  have lo : A ≤ 2^T*(3*oddValue k+1) := by dsimp [A]; rw [factor,pow_succ]; omega
  have hi : 2^T*(3*oddValue k+1)<A+W := by dsimp [A,W]; rw [factor,pow_succ]; omega
  have low := can.lower
  have high := can.upper
  have scale : 2^(3*k+4)*q = 2^T*(2^s*q) := by rw [←exps,pow_add,Nat.mul_assoc]
  rw [scale] at low high
  change A ≤ 2^T*(2^s*q) at low
  change 2^T*(2^s*q)<8*3^(T+1)+2^T at high
  have top : 2^T*(2^s*q)<A+W := by
    change 2^T*(2^s*q)<7*3^(T+1)+2^T+3^(T+1)
    omega
  have width : W ≤ 2^T * 3^(m+1) := width_of_two_fifths enough
  have force {x y : ℕ} (hx : A ≤ 2^T*x) (hy : 2^T*y<A+W)
      (cong : Nat.ModEq (3^(m+1)) x y) : ¬x<y := by
    intro lt
    have gap := Nat.mul_le_mul_left (2^T) (cong.add_le_of_lt lt)
    rw [Nat.mul_add] at gap
    omega
  have h₁ := force lo top same
  have h₂ := force low hi same.symm
  exact (next_crossing_iff safe).mpr ⟨q,by change 3*oddValue k+1=2^s*q; omega⟩

#print axioms crossing_iff_candidate

set_option maxRecDepth 10000 in
/-- The last eight ordinary digits before return 64 have payload 3342. -/
theorem seed64_recent : recent 122 8=3342 := by decide +kernel

/-- A concrete exclusion: the small interval is [22188,25356] and the unique
    class allowed by the last eight bits is 18217 modulo 19683. -/
theorem seed64_excluded (q : ℕ) : ¬Candidate 64 8 (recent 122 8) q := by
  intro h
  have lo := h.lower
  have hi := h.upper
  have residue := h.residue
  rw [elapsed_sixty_four] at lo hi residue
  rw [seed64_recent] at residue
  have eq : Nat.ModEq (3^9) (2^74*18217) (3*3342+2^8) := by decide
  have corr : Nat.ModEq (3^9) (2^74*q) (3*3342+2^8) := by simpa only using residue
  have qr := cancel_two (corr.trans eq.symm)
  change q%19683=18217 at qr
  norm_num at lo hi
  omega

theorem seed64_next_safe : elapsed 65 ≤ 3*65 := by
  apply safe_of_no_candidate (k:=64) (p:=122) (m:=8)
  · rw [elapsed_sixty_four]; decide
  · rw [elapsed_sixty_four]
  · exact seed64_excluded

#print axioms seed64_next_safe
#print axioms crossing_candidate
#print axioms candidate_unique
#print axioms ninth_checkpoint_unique

end Antihydra.AcceleratedSuffix
