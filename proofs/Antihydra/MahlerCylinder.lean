import proofs.Antihydra.MahlerOptimalUpper

namespace Antihydra.MahlerCylinder

open Finset
open private append_parity agree from proofs.Antihydra.Proof

private theorem low_parity {j k : ℕ} (h : j < k) (x r : ℕ) :
    height j (x+2^k*r)%2=height j x%2 := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
  have e : x+2^k*r=x+2^j*(2*(2^l*r)) := by rw [hl,pow_add,pow_succ]; ring
  rw [e,(lift j x _).1,show 3^j*(2*(2^l*r))=2*(3^j*(2^l*r)) by ring,Nat.add_mul_mod_self_left]

/-- Every continuation of length m occurs at a positive integer lift of the
    chosen low-bit prefix. The bound on s selects one full residue system. -/
theorem prescribe (L x m : ℕ) (p : ℕ → ℕ) (bit : ∀ i, p i < 2) :
    ∃ s < 2^m, ∀ i < m, height (L+i) (x+2^L*s)%2=p i := by
  induction m with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ m ih =>
    obtain ⟨s,hs,h⟩ := ih
    let y := x+2^L*s
    obtain ⟨a,ha,endbit⟩ := append_parity (L+m) y (p m) (bit m)
    refine ⟨s+2^m*a,?_,?_⟩
    · have t := Nat.mul_le_mul_left (2^m) ha
      rw [pow_succ]
      omega
    · intro i hi
      have eq : x+2^L*(s+2^m*a)=y+2^(L+m)*a := by dsimp [y]; rw [pow_add]; ring
      rw [eq]
      by_cases last : i=m
      · simpa [last] using endbit
      · rw [low_parity (show L+i<L+m by omega)]
        exact h i (by omega)

private def plan (m i : ℕ) : ℕ := if i<2*m then i%2 else 1

private theorem plan_bit (m i : ℕ) : plan m i<2 := by unfold plan; split <;> omega

/-- After an arbitrary safe prefix, genuine integer seeds can first fail
    following m even/odd pairs and exactly C+m+1 final odd positions. -/
theorem planned_failure {L C : ℕ} (safe : ¬haltedBy L 8) (cred : credit L 8=C) (m : ℕ) :
    ∃ s < 2^(3*m+C+1), let y := 8+2^L*s
      (∀ i<3*m+C+1, height (L+i) y%2=plan m i) ∧
      ¬haltedBy (L+3*m+C) y ∧ credit (L+3*m+C+1) y = -1 := by
  obtain ⟨s,hs,digits⟩ := prescribe L 8 (3*m+C+1) (plan m) (plan_bit m)
  refine ⟨s,hs,digits,?_⟩
  let y := 8+2^L*s
  have start : credit L y=C := (lift L 8 s).2.trans cred
  have pairs (k : ℕ) (hk : k≤m) : credit (L+2*k) y=(C:ℤ)+k := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have e := digits (2*k) (by omega)
      have o := digits (2*k+1) (by omega)
      change height (L+2*k) y%2=_ at e
      change height (L+(2*k+1)) y%2=_ at o
      rw [plan,if_pos (by omega),show 2*k%2=0 by omega] at e
      rw [plan,if_pos (by omega),show (2*k+1)%2=1 by omega] at o
      rw [show L+2*(k+1)=L+(2*k+1)+1 by omega,credit,o,
        show L+(2*k+1)=(L+2*k)+1 by omega,credit,e,ih (by omega)]
      push_cast
      omega
  have odds (k : ℕ) (hk : k≤C+m+1) :
      credit (L+2*m+k) y=(C:ℤ)+m-k := by
    induction k with
    | zero => simpa using pairs m le_rfl
    | succ k ih =>
      have b := digits (2*m+k) (by omega)
      change height (L+(2*m+k)) y%2=_ at b
      simp [plan] at b
      rw [←Nat.add_assoc] at b
      rw [Nat.add_succ,credit,b,ih (by omega)]
      push_cast
      omega
  constructor
  · rintro ⟨t,ht,neg⟩
    change credit t y < 0 at neg
    by_cases early : t ≤ L
    · have same := agree early 8 s
      change credit t y=credit t 8 at same
      exact safe ⟨t,early,same ▸ neg⟩
    · by_cases alt : t ≤ L+2*m
      · let k := (t-L)/2
        have kk : k≤m := by dsimp [k]; omega
        have pair := pairs k kk
        by_cases even : t=L+2*k
        · rw [even,pair] at neg; omega
        · have dk := digits (2*k) (by dsimp [k]; omega)
          change height (L+2*k) y%2=_ at dk
          rw [plan,if_pos (by dsimp [k]; omega),show 2*k%2=0 by omega] at dk
          rw [show t=(L+2*k)+1 by dsimp [k] at *; omega,credit,dk,pair] at neg
          omega
      · let k := t-(L+2*m)
        have eq := odds k (by dsimp [k]; omega)
        rw [show L+2*m+k=t by dsimp [k]; omega] at eq
        omega
  · change credit (L+3*m+C+1) y = -1
    have h := odds (C+m+1) le_rfl
    rw [show L+2*m+(C+m+1)=L+3*m+C+1 by omega] at h
    push_cast at h
    omega

#print axioms prescribe
#print axioms planned_failure

end Antihydra.MahlerCylinder
