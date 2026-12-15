import proofs.Antihydra.AcceleratedTerminalOctal

namespace Antihydra.AcceleratedCriticalLifts

open AcceleratedReturn

private theorem period (m : ℕ) : ∃ h, 8^(6*3^m)=1+57*3^m*h := by
  induction m with
  | zero => exact ⟨4599,by decide⟩
  | succ m ih =>
    obtain ⟨h,eq⟩ := ih
    refine ⟨h+57*3^m*h^2+1083*(3^m)^2*h^3,?_⟩
    rw [pow_succ 3 m,←Nat.mul_assoc,pow_mul,eq]; ring

private theorem repeat_period (m j : ℕ) : ∃ h, 8^(6*3^m*j)=1+57*3^m*h := by
  obtain ⟨v,one⟩ := period m
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨u,old⟩ := ih
    refine ⟨u+v+57*3^m*u*v,?_⟩
    rw [Nat.mul_succ,pow_add,old,one]; ring

private theorem translate (u q : ℕ) : Z (u+2*q)=Z u+3*q := by
  unfold Z; omega

private theorem shift (u L q : ℕ) : Z^[L] (u+2^L*q)=Z^[L] u+3^L*q := by
  induction L generalizing u q with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pow_succ 2,
      show 2^L*2*q=2*(2^L*q) by ring,translate,
      show 3*(2^L*q)=2^L*(3*q) by ring,ih,pow_succ]
    ring

private theorem same_prefix (u L q i : ℕ) (h : i<L) :
    (Z^[i] (u+2^L*q))%2=(Z^[i] u)%2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+1≤L by omega)
  rw [hd,show i+1+d=i+(d+1) by omega,pow_add, Nat.mul_assoc,shift,pow_succ]
  have f : 3^i*(2^d*2*q)=2*(3^i*2^d*q) := by ring
  rw [f]; omega

/-- Every fixed genuine finite history has lifts ending at 8k with a fixed
    odd cofactor of 57k+1. The number r of neutral triples is unbounded
    with cofactor less than 114·3^L, simultaneously for all thresholds. -/
theorem sharp_past (u L : ℕ) : ∃ c : ℕ, 0<c ∧ c%2=1 ∧ c<114*3^L ∧
    ∀ R, ∃ x k r : ℕ, R≤r ∧
      (∀ i<L, (Z^[i] x)%2=(Z^[i] u)%2) ∧
      Z^[L] x=8*k ∧ 57*k+1=8^r*c ∧ padicValNat 2 (57*k+1)=3*r := by
  let v := Z^[L] u
  have cp : Nat.Coprime 16 (3^L) := (by decide : Nat.Coprime 16 3).pow_right L
  let z := Nat.chineseRemainder cp 0 v
  have zd : 16∣z.val := Nat.modEq_zero_iff_dvd.mp z.property.1
  have zm := z.property.2
  have lim : z.val<16*3^L := Nat.chineseRemainder_lt_mul cp 0 v (by decide) (by positivity)
  obtain ⟨b,hb⟩ := zd
  let a := 2*b
  let c := 57*a+1
  have cp' : 0<c := by dsimp [c]; omega
  have odd : c%2=1 := by dsimp [c,a]; omega
  have bound : c<114*3^L := by dsimp [c,a]; omega
  have base : Nat.ModEq (3^L) (8*a) v := by
    have e : 8*a=z.val := by dsimp [a]; omega
    rwa [e]
  refine ⟨c,cp',odd,bound,fun R => ?_⟩
  let j := R+57*(v+1)
  let r := 6*3^L*j
  have rj : j≤r := by
    dsimp [r]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h,periodEq⟩ := repeat_period L j
  let k := a+3^L*h*c
  have eq : 57*k+1=8^r*c := by
    change 57*(a+3^L*h*c)+1=8^(6*3^L*j)*c
    rw [periodEq]; dsimp [c]; ring
  have residue : Nat.ModEq (3^L) (8*k) v := by
    apply Nat.ModEq.trans _ base
    have diff : 8*k=8*a+3^L*(8*h*c) := by dsimp [k]; ring
    rw [diff]; simp [Nat.ModEq]
  have large : v≤8*k := by
    have ll := Nat.lt_two_pow_self (n:=r)
    have cpow : 2^r≤8^r := Nat.pow_le_pow_left (by decide) r
    have big : 8^r≤8^r*c := Nat.le_mul_of_pos_right _ cp'
    dsimp [j] at rj
    omega
  obtain ⟨q,diff⟩ := (Nat.modEq_iff_dvd' large).mp residue.symm
  have endpoint : 8*k=v+3^L*q := by omega
  refine ⟨u+2^L*q,k,r,by dsimp [j] at rj; omega,same_prefix u L q,?_,eq,?_⟩
  · rw [shift,endpoint]
  · rw [eq,padicValNat.mul (by positivity : 8^r≠0) (by omega : c≠0),
      show (8:ℕ)=2^3 by decide,←pow_mul,padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (show ¬2∣c by omega),Nat.add_zero]

#print axioms sharp_past

end Antihydra.AcceleratedCriticalLifts
