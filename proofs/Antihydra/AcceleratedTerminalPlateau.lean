import proofs.Antihydra.AcceleratedReturn

namespace Antihydra.AcceleratedTerminalPlateau

open AcceleratedReturn

/-- Valuation measuring the number of initial neutral triples. -/
def order (u : ℕ) := padicValNat 2 (19*u+9)

/-- One neutral triple at credit zero reads `100`. -/
def neutral (u : ℕ) : Prop := u%2=1 ∧ Z u%2=0 ∧ Z (Z u)%2=0

theorem neutral_iff (u : ℕ) : neutral u ↔ u%8=5 := by
  unfold neutral Z; omega

theorem neutral_iff_order (u : ℕ) : neutral u ↔ 3≤order u := by
  rw [neutral_iff,order,←padicValNat_dvd_iff_le (p:=2) (by omega : 19*u+9≠0)]
  change u%8=5 ↔ 8∣19*u+9
  omega

private theorem even_iff (u : ℕ) : u%2=0 ↔ order u=0 := by
  have pos : 1≤order u ↔ 2∣19*u+9 := by
    rw [order,←padicValNat_dvd_iff_le (p:=2) (by omega : 19*u+9≠0),pow_one]
  omega

/-- A neutral triple divides the signal by eight and multiplies it by 27. -/
theorem transfer {u : ℕ} (h : neutral u) : 8*(19*(Z^[3] u)+9)=27*(19*u+9) := by
  have eq := (neutral_iff u).mp h
  change 8*(19*(Z (Z (Z u)))+9)=27*(19*u+9)
  unfold Z; omega

private theorem order_step {u : ℕ} (h : neutral u) : 3+order (Z^[3] u)=order u := by
  have eq := congrArg (padicValNat 2) (transfer h)
  rw [padicValNat.mul (by decide : 8≠0) (by omega : 19*(Z^[3] u)+9≠0),
    padicValNat.mul (by decide : 27≠0) (by omega : 19*u+9≠0)] at eq
  have v8 : padicValNat 2 8=3 := by change padicValNat 2 (2^3)=3; rw [padicValNat.prime_pow]
  have v27 : padicValNat 2 27=0 := padicValNat.eq_zero_of_not_dvd (by decide)
  simpa only [order,v8,v27,zero_add] using eq

theorem order_at {u j : ℕ} (h : j≤order u/3) : 3*j+order (Z^[3*j] u)=order u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (by omega)
    have take : neutral (Z^[3*j] u) := (neutral_iff_order _).mpr (by omega)
    have next := order_step take
    rw [show 3*(j+1)=3+3*j by omega,Function.iterate_add_apply]
    omega

theorem neutral_at {u j : ℕ} (h : j<order u/3) : neutral (Z^[3*j] u) := by
  have e := order_at (u:=u) (j:=j) (by omega)
  exact (neutral_iff_order _).mpr (by omega)

theorem exit_order (u : ℕ) : order (Z^[3*(order u/3)] u)=order u%3 := by
  have e := order_at (u:=u) (j:=order u/3) le_rfl
  omega

theorem exit_even_iff (u : ℕ) : (Z^[3*(order u/3)] u)%2=0 ↔ order u%3=0 := by
  rw [even_iff,exit_order]

theorem exit_other {u : ℕ} (h : order u%3≠0) :
    let v := Z^[3*(order u/3)] u
    v%2=1 ∧ (Z v%2=1 ∨ Z (Z v)%2=1) := by
  let v := Z^[3*(order u/3)] u
  have odd : v%2=1 := by have f := exit_even_iff u; dsimp [v]; omega
  have ex := exit_order u
  have n : ¬neutral v := by rw [neutral_iff_order]; dsimp [v]; omega
  change v%2=1 ∧ (Z v%2=1 ∨ Z (Z v)%2=1)
  refine ⟨odd,?_⟩; unfold neutral at n; omega

private theorem order_at_entry (k : ℕ) : order (27*k)=padicValNat 2 (57*k+1) := by
  rw [order,show 19*(27*k)+9=9*(57*k+1) by ring,
    padicValNat.mul (by decide : 9≠0) (by omega : 57*k+1≠0),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣9),zero_add]

/-- A succession of neutral triples followed by a zero has an exact length. -/
theorem drop_length {k r : ℕ} (prev : ∀ i<r, (Z^[3*i] (27*k))%8=5)
    (stop : (Z^[3*r] (27*k))%2=0) : 3*r=padicValNat 2 (57*k+1) := by
  rw [←order_at_entry]
  have le : r≤order (27*k)/3 := by
    by_contra! high
    have three := (neutral_iff_order _).mp ((neutral_iff _).mpr (prev _ high))
    have e := exit_order (27*k)
    omega
  have landing := order_at le
  have zero := (even_iff _).mp stop
  omega

/-- Starting at a multiple of 27, the first triple differing from `100`
starts with a zero precisely in this valuation class. -/
theorem drops_iff (k : ℕ) :
    (∃ r, (∀ i<r, (Z^[3*i] (27*k))%8=5) ∧ (Z^[3*r] (27*k))%2=0) ↔
    padicValNat 2 (57*k+1)%3=0 := by
  constructor
  · rintro ⟨r,prev,stop⟩
    rw [←drop_length prev stop]; omega
  · rw [←order_at_entry]
    intro yes
    exact ⟨_,fun i hi => (neutral_iff _).mp (neutral_at hi),(exit_even_iff _).mpr yes⟩

/-- Exact dyadic order is a single residue in the next larger modulus. -/
private theorem order_eq_iff_residue {n t : ℕ} (hn : n≠0) :
    padicValNat 2 n=t ↔ n%2^(t+1)=2^t := by
  classical
  have small : (2:ℕ)^t<2^(t+1) := by
    rw [pow_succ]
    have p : 0<(2:ℕ)^t := by positivity
    omega
  have hlow : 2^t∣n ↔ t≤padicValNat 2 n := padicValNat_dvd_iff_le (p:=2) hn
  have high : 2^(t+1)∣n ↔ t+1≤padicValNat 2 n := padicValNat_dvd_iff_le (p:=2) hn
  constructor
  · intro eq
    obtain ⟨q,hq⟩ := hlow.mpr eq.ge
    have odd : q%2=1 := by
      by_contra! no
      obtain ⟨b,hb⟩ : 2∣q := by omega
      have hd : 2^(t+1)∣n := ⟨b,by rw [hq,hb,pow_succ]; ring⟩
      have bad := high.mp hd
      omega
    rw [hq,pow_succ,Nat.mul_mod_mul_left,odd,Nat.mul_one]
  · intro eq
    have residue : Nat.ModEq (2^(t+1)) n (2^t) := by rwa [Nat.ModEq,Nat.mod_eq_of_lt small]
    have lo := hlow.mp ((residue.dvd_iff (pow_dvd_pow 2 (by omega : t≤t+1))).mpr dvd_rfl)
    have hi : ¬2^(t+1)∣n := by
      rw [Nat.dvd_iff_mod_eq_zero,eq]; positivity
    have := mt high.mpr hi
    omega

/-- On each triadic progression, every interval of 2^(t+1) successive
indices contains exactly one whose signal has 2-adic valuation t. -/
theorem unique_in_progression (a m b t : ℕ) :
    ∃! i : Fin (2^(t+1)), padicValNat 2 (57*(a+3^m*(b+i.val))+1)=t := by
  let D := 2^(t+1)
  let F (i : Fin D) : Fin D := ⟨(57*(a+3^m*(b+i.val))+1)%D,Nat.mod_lt _ (by dsimp [D]; positivity)⟩
  have F_inj : Function.Injective F := by
    intro i j e
    have raw := congrArg Fin.val e
    change Nat.ModEq D (57*(a+3^m*(b+i.val))+1) (57*(a+3^m*(b+j.val))+1) at raw
    have eqI (v : ℕ) : 57*(a+3^m*(b+v))+1=57*3^m*v+(57*(a+3^m*b)+1) := by ring
    rw [eqI,eqI] at raw
    have mult := Nat.ModEq.add_right_cancel' _ raw
    have co : Nat.Coprime D (57*3^m) := by
      apply Nat.Coprime.pow_left
      exact (by decide : Nat.Coprime 2 57).mul_right ((by decide : Nat.Coprime 2 3).pow_right _)
    have red := mult.cancel_left_div_gcd (by dsimp [D]; positivity)
    rw [co.gcd_eq_one,Nat.div_one] at red
    exact Fin.ext (red.eq_of_lt_of_lt i.isLt j.isLt)
  have onto := Finite.injective_iff_surjective.mp F_inj
  let goal : Fin D := ⟨2^t,by
    dsimp [D]; rw [pow_succ]
    have hp : 0<(2:ℕ)^t := by positivity
    omega⟩
  obtain ⟨i,hi⟩ := onto goal
  have cond (j : Fin D) : padicValNat 2 (57*(a+3^m*(b+j.val))+1)=t ↔ F j=goal := by
    rw [order_eq_iff_residue (by omega),Fin.ext_iff]
  exact ⟨i,(cond i).mpr hi,fun j hj => F_inj (((cond j).mp hj).trans hi.symm)⟩

/-- Every triadic class contains arbitrarily large plateau entries of every order. -/
theorem all_orders_in_class (a m t L : ℕ) :
    ∃ k≥L, Nat.ModEq (3^m) k a ∧ padicValNat 2 (57*k+1)=t := by
  obtain ⟨i,h,_⟩ := unique_in_progression a m L t
  refine ⟨a+3^m*(L+i.val),?_,?_,h⟩
  · have p : 0<(3:ℕ)^m := by positivity
    have := Nat.mul_le_mul_right (L+i.val) p
    omega
  · simp [Nat.ModEq]

/-- No positive period eventually decides the plateau exit, even when the
first entry is restricted to an arbitrary triadic class. -/
theorem no_eventual_period {P : ℕ} (hP : 0<P) (a m K : ℕ) :
    ∃ k≥K, Nat.ModEq (3^m) k a ∧
      ¬(padicValNat 2 (57*k+1)%3=0 ↔ padicValNat 2 (57*(k+P)+1)%3=0) := by
  let e := padicValNat 2 P
  let t := 3*(e+1)+(if e%3=0 then 1 else 0)
  have high : e+1≤t := by dsimp [t]; split <;> omega
  have opposite : ¬(t%3=0 ↔ e%3=0) := by dsimp [t]; split <;> omega
  obtain ⟨k,large,cl,exact⟩ := all_orders_in_class a m t K
  have div : 2^(e+1)∣57*k+1 :=
    (padicValNat_dvd_iff_le (p:=2) (by omega : 57*k+1≠0)).mpr (by omega)
  have valP : padicValNat 2 (57*P)=e := by
    rw [padicValNat.mul (by decide : 57≠0) hP.ne',
      padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣57),zero_add]
  have moved : padicValNat 2 (57*(k+P)+1)=e := by
    rw [order_eq_iff_residue (by omega),show 57*(k+P)+1=(57*k+1)+(57*P) by ring,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd div,zero_add,Nat.mod_mod]
    exact (order_eq_iff_residue (by positivity : 57*P≠0)).mp valP
  exact ⟨k,large,cl,by rwa [exact,moved]⟩

#print axioms no_eventual_period

#print axioms unique_in_progression
#print axioms all_orders_in_class

#print axioms transfer
#print axioms order_at
#print axioms exit_other
#print axioms drop_length
#print axioms drops_iff

end Antihydra.AcceleratedTerminalPlateau
