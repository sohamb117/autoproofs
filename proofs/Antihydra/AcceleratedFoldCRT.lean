import proofs.Antihydra.AcceleratedDouble
import proofs.Antihydra.AcceleratedFoldEntropy

namespace Antihydra.AcceleratedFoldCRT

open AcceleratedFold

theorem modulus_pos {d : ℕ} (hd : 0<d) : 0<modulus d :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) hd.ne')

private theorem modulus_two (d : ℕ) : Nat.Coprime (modulus d) (2^d) :=
  (Nat.coprime_sub_self_left (Nat.pow_le_pow_left (by decide : 2≤3) d)).mpr
    (((by decide : Nat.Coprime 3 2).pow_left d).pow_right d)

private theorem modulus_three (d : ℕ) : Nat.Coprime (modulus d) (3^d) :=
  (Nat.coprime_self_sub_left (Nat.pow_le_pow_left (by decide : 2≤3) d)).mpr
    (((by decide : Nat.Coprime 2 3).pow_left d).pow_right d)

theorem neighboring_moduli (d : ℕ) : Nat.Coprime (modulus d) (modulus (d+1)) := by
  have h := Nat.pow_le_pow_left (by decide : 2≤3) d
  have e : modulus (d+1) = 2^d+3*modulus d := by unfold modulus; rw [pow_succ,pow_succ]; omega
  rw [e,Nat.coprime_add_mul_right_right]
  exact modulus_two d

/-- Numerical endpoints 9(x+u)+r with the last two ordinary rounds fixed
    modulo 9. The preceding endpoint is 4(x+u)+floor(4r/9). -/
def previousRaw (d u r x : ℕ) := 2^d*(4*x+3*u+4*r/9)
def currentRaw (d u r x : ℕ) := 2^(d+1)*(9*x+8*u+r)

def residuePair {d : ℕ} (hd : 0<d) (u r : ℕ) (x : Fin (modulus d*modulus (d+1))) :
    Fin (modulus d) × Fin (modulus (d+1)) :=
  (⟨previousRaw d u r x%modulus d,Nat.mod_lt _ (modulus_pos hd)⟩,
   ⟨currentRaw d u r x%modulus (d+1),Nat.mod_lt _ (modulus_pos (by omega))⟩)

/-- Over a full numerical endpoint period the two residues at adjacent
    half-lengths take every pair of values exactly once. -/
theorem pair_bijective {d : ℕ} (hd : 0<d) (u r : ℕ) :
    Function.Bijective (residuePair hd u r) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  intro x y eq
  have prev : Nat.ModEq (modulus d) (previousRaw d u r x) (previousRaw d u r y) :=
    congrArg Fin.val (congrArg Prod.fst eq)
  have cur : Nat.ModEq (modulus (d+1)) (currentRaw d u r x) (currentRaw d u r y) :=
    congrArg Fin.val (congrArg Prod.snd eq)
  unfold previousRaw at prev
  unfold currentRaw at cur
  have p := prev.cancel_left_of_coprime (modulus_two d).gcd_eq_one
  have c := cur.cancel_left_of_coprime (modulus_two (d+1)).gcd_eq_one
  have p' := Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ p)
  have c' := Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ c)
  have co2 := (modulus_two d).of_dvd_right (dvd_pow_self 2 hd.ne')
  have co3 := (modulus_three (d+1)).of_dvd_right (dvd_pow_self 3 (by omega))
  have P := p'.cancel_left_of_coprime (show Nat.Coprime (modulus d) 4 from co2.pow_right 2).gcd_eq_one
  have C := c'.cancel_left_of_coprime (show Nat.Coprime (modulus (d+1)) 9 from co3.pow_right 2).gcd_eq_one
  have full := (Nat.modEq_and_modEq_iff_modEq_mul (neighboring_moduli d)).mp ⟨P,C⟩
  exact Fin.ext (full.eq_of_lt_of_lt x.isLt y.isLt)

/-- Exact count for any restrictions on the two residues. -/
theorem independent_counts {d : ℕ} (hd : 0<d) (u r : ℕ)
    (A : Fin (modulus d) → Prop) (B : Fin (modulus (d+1)) → Prop)
    [DecidablePred A] [DecidablePred B] :
    Fintype.card {x : Fin (modulus d*modulus (d+1)) //
      A (residuePair hd u r x).1 ∧ B (residuePair hd u r x).2} =
    Fintype.card {a // A a} * Fintype.card {b // B b} := by
  let e := Equiv.ofBijective (residuePair hd u r) (pair_bijective hd u r)
  let lift := e.subtypeEquiv (p:=fun x => A (residuePair hd u r x).1 ∧ B (residuePair hd u r x).2)
    (q:=fun z => A z.1 ∧ B z.2) (fun _ => Iff.rfl)
  let split : {z : Fin (modulus d) × Fin (modulus (d+1)) // A z.1 ∧ B z.2} ≃
      {a // A a} × {b // B b} :=
    { toFun := fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr (lift.trans split)).trans (Fintype.card_prod _ _)

#print axioms pair_bijective
#print axioms independent_counts

end Antihydra.AcceleratedFoldCRT
