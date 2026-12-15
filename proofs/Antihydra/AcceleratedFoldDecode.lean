import proofs.Antihydra.AcceleratedFoldReduce

namespace Antihydra.AcceleratedFoldDecode

open Finset AcceleratedFold AcceleratedFoldReduce

/-- The last coefficient of an ordinary numerator in dimension d+1.
The coefficient of that digit is 2^d, its own inverse modulo three. -/
private def lastDigit (d X : ℕ) := ((X%3)*(2^d%3))%3

/-- Decode a stable ordinary numerator and sum its digits. A failed
exact division or a nonzero final remainder rejects the candidate. -/
def decode : ℕ → ℕ → Option ℕ
  | 0, X => if X=0 then some 0 else none
  | d+1, X =>
    let b := lastDigit d X
    let Y := (X-2^d*b)/3
    if 3*Y+2^d*b=X then (decode d Y).map (·+b) else none

private theorem value_succ {d : ℕ} (f : Fin (d+1) → ℕ) :
    value f = 3*value (fun i : Fin d => f i.castSucc)+2^d*f (Fin.last d) := by
  simp only [value,Fin.sum_univ_castSucc,Fin.val_last,weight,Fin.coe_castSucc,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_sum]
  rw [Nat.mul_comm (2^d)]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi := i.isLt
  rw [show d-i.val=(d-1-i.val)+1 by omega,pow_succ]
  ring

private theorem total_succ {d : ℕ} (f : Fin (d+1) → ℕ) :
    total f = total (fun i : Fin d => f i.castSucc)+f (Fin.last d) := by
  simp [total,Fin.sum_univ_castSucc]

private theorem recover_digit (d Y b : ℕ) (small : b≤2) :
    lastDigit d (3*Y+2^d*b)=b := by
  have unit : Nat.ModEq 3 (2^d * 2^d) 1 := by
    simpa only [←mul_pow,one_pow] using (show Nat.ModEq 3 4 1 by decide).pow d
  have residue : Nat.ModEq 3 ((3*Y+2^d*b)*2^d) b := by
    calc (3*Y+2^d*b)*2^d = 3*(Y*2^d)+(2^d*2^d)*b := by ring
         _ ≡ 0+(1*b) [MOD 3] := ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))).add (unit.mul_right b)
         _ = b := by simp
  change ((3*Y+2^d*b)%3*(2^d%3))%3=b
  rw [←Nat.mul_mod]
  exact Eq.trans residue (Nat.mod_eq_of_lt (by omega : b<3))

/-- Every stable representation is recognized with its exact count. -/
theorem decode_value {d : ℕ} (f : Fin d → ℕ) (stable : ∀i,f i≤2) :
    decode d (value f) = some (total f) := by
  induction d with
  | zero => simp [decode,value,total]
  | succ d ih =>
    let g (i : Fin d) := f i.castSucc
    let b := f (Fin.last d)
    have hb : b≤2 := stable _
    have v : value f=3*value g+2^d*b := value_succ _
    have cnt : total f=total g+b := total_succ _
    have erase : (3*value g+2^d*b-2^d*b)/3=value g := by omega
    simp only [v,cnt,decode,recover_digit d (value g) b hb,erase,if_true]
    rw [ih g (fun i => stable i.castSucc)]
    rfl

/-- A successful ordinary decode provides an actual stable representation. -/
theorem decode_sound {d X s : ℕ} (h : decode d X=some s) :
    ∃ f : Fin d → ℕ, (∀i,f i≤2) ∧ value f=X ∧ total f=s := by
  induction d generalizing X s with
  | zero =>
    by_cases hx : X=0
    · subst X
      simp [decode] at h
      exact ⟨Fin.elim0,(fun i => i.elim0),by simp [value],by simpa [total] using h⟩
    · simp [decode,hx] at h
  | succ d ih =>
    let b := lastDigit d X
    let Y := (X-2^d*b)/3
    have bound : b≤2 := by dsimp [b,lastDigit]; omega
    by_cases eq : 3*Y+2^d*b=X
    · change (if 3*Y+2^d*b=X then (decode d Y).map (·+b) else none)=some s at h
      rw [if_pos eq] at h
      cases hD : decode d Y with
      | none => simp [hD] at h
      | some n =>
        obtain ⟨g,hs,hv,ht⟩ := ih hD
        let f : Fin (d+1)→ℕ := Fin.lastCases b g
        have tail (i : Fin d) : f i.castSucc = g i := by simp [f]
        have last : f (Fin.last d)=b := by simp [f]
        refine ⟨f,fun i => Fin.lastCases (last ▸ bound) (fun j => tail j ▸ hs j) i,?_,?_⟩
        · rw [value_succ,last]
          simpa only [tail,hv] using eq
        · rw [total_succ,last]
          simp only [tail,ht]
          simpa [hD] using h
    · change (if 3*Y+2^d*b=X then (decode d Y).map (·+b) else none)=some s at h
      rw [if_neg eq] at h
      contradiction

/-- The minimum digit count among the three possible ordinary lifts of a
residue. Stable numerators never exceed twice the modulus. -/
def digitSum (d R : ℕ) : ℕ :=
  let Q := modulus d
  let x := R%Q
  let cost (n : ℕ) := (decode d n).getD (2*d+1)
  min (cost x) (min (cost (x+Q)) (cost (x+2*Q)))

private theorem stable_total {d : ℕ} {f : Fin d→ℕ} (stable : ∀i,f i≤2) :
    total f≤2*d := by
  calc total f ≤ ∑ _ : Fin d, 2 := sum_le_sum (fun i _ => stable i)
       _ = 2*d := by simp [Nat.mul_comm]

theorem digitSum_of_minimal {d : ℕ} (hd : 0<d) (R : ℕ) (f : Fin d → ℕ)
    (hf : ∀i, f i≤2) (same : Nat.ModEq (modulus d) (value f) R)
    (bound : ∀ g : Fin d → ℕ, (∀i,g i≤2) → value g ≤ 2*modulus d)
    (minimal : ∀ g : Fin d → ℕ, (∀i,g i≤2) → Nat.ModEq (modulus d) (value g) R →
      total f ≤ total g) : digitSum d R=total f := by
  let Q := modulus d
  let x := R%Q
  let cost (n : ℕ) := (decode d n).getD (2*d+1)
  change min (cost x) (min (cost (x+Q)) (cost (x+2*Q))) = total f
  have qpos : 0<Q := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega : d≠0))
  have reduced : Nat.ModEq Q x R := Nat.mod_modEq _ _
  have residues (j : ℕ) : Nat.ModEq Q (x+j*Q) R := by
    calc x+j*Q ≡ x + 0 [MOD Q] := (Nat.ModEq.refl x).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
         _ ≡ R [MOD Q] := by simpa using reduced
  have lower (n : ℕ) (hn : Nat.ModEq Q n R) : total f ≤ cost n := by
    cases H : decode d n with
    | none => simp [cost,H]; have := stable_total hf; omega
    | some s =>
      obtain ⟨g,stable,hv,ht⟩ := decode_sound H
      simp only [cost,H,Option.getD_some]
      exact ht ▸ minimal g stable (hv ▸ hn)
  have eq : (value f)%Q=x := same
  have vb : value f≤2*Q := bound f hf
  have small : (value f)/Q≤2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul qpos).mpr
    omega
  have list : value f=x ∨ value f=x+Q ∨ value f=x+2*Q := by
    have div := Nat.mod_add_div (value f) Q
    rw [eq] at div
    generalize hj : value f/Q=j at small div
    interval_cases j <;> simp_all [Nat.mul_comm]
  have good : cost (value f) = total f := by simp [cost,decode_value f hf]
  apply Nat.le_antisymm
  · rcases list with h|h|h <;> rw [h] at good
    · exact (min_le_left _ _).trans good.le
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans good.le)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans good.le)
  · exact le_min (lower x reduced) (le_min (lower _ (by simpa using residues 1)) (lower _ (residues 2)))

#print axioms digitSum_of_minimal

end Antihydra.AcceleratedFoldDecode
