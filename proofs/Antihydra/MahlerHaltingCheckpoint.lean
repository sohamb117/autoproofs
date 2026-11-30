import proofs.Antihydra.MahlerHaltingPlateau

namespace Antihydra.MahlerHaltingCheckpoint

open MahlerOrbit MahlerQuarter HaltingResidual MahlerHaltingPlateau AcceleratedTerminalPlateau
open private credit_step from proofs.Antihydra.HaltingResidual
open private state state_add state_eq bit_state plateau_bits exit_bits from proofs.Antihydra.MahlerHaltingPlateau

private noncomputable abbrev Q (n : ℕ) : ℝ := weight n*f n

private theorem odd_equal {n : ℕ} (z : evenBit n=0) : Q (n+1)=Q n := by
  have d := odd_step n z
  unfold deficit at d
  change weight (n+1)*f (n+1)=weight n*f n
  linarith

/-- A solvent orbit cannot recover from a residual at or below the fixed
    point to a residual strictly above it. -/
private theorem before_positive {T : ℕ} (safe : ∀ n≤T, 0≤credit n 8) (high : 9/19<Q T)
    {n : ℕ} (le : n≤T) : 9/19<Q n := by
  by_contra! cross
  have go (j : ℕ) (bound : n+j≤T) : 0≤deficit (n+j) := by
    induction j with
    | zero => simpa [deficit,Q] using (sub_nonneg.mpr cross : 0≤9/19-Q n)
    | succ j ih =>
      have d := ih (by omega)
      rw [Nat.add_succ]
      rcases bit_cases (n+j) with z|o
      · rwa [odd_step _ z]
      · have w : 1≤weight (n+j) := one_le_zpow₀ (by norm_num) (safe _ (by omega))
        rw [even_step _ o]
        linarith
  have d := go (T-n) (by omega)
  rw [show n+(T-n)=T by omega] at d
  change 0≤9/19-Q T at d
  linarith

private theorem hit_before {T : ℕ} (safe : ∀ n≤T, 0≤credit n 8)
    (high : 9/19+1/6<Q T) {n : ℕ} (le : n≤T) (pos : 1≤credit n 8)
    (hit : evenBit n=1) : 9/19+1/6<Q n := by
  by_cases eq : n=T
  · simpa only [eq] using high
  have next := before_positive safe (by linarith) (n:=n+1) (by omega)
  have w : (3/2:ℝ)≤weight n := by
    unfold weight
    calc (3/2:ℝ) = (3/2:ℝ)^(1:ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) pos
  have d := even_step n hit
  change 9/19-Q (n+1)=(27/8)*(9/19-Q n)+(9/8)*(weight n-1) at d
  linarith

private theorem landing {t c T : ℕ} (le : t≤T) (hc : credit t 8=c)
    (safe : ∀ n≤T, 0≤credit n 8) (high : 9/19+1/6<Q T) (low : Q t≤9/19+1/6) :
    t+c<T ∧ credit (t+c) 8=0 ∧ Q (t+c)=Q t := by
  have go (j : ℕ) (dc : j≤c) (bound : t+j≤T) : credit (t+j) 8=(c:ℤ)-j ∧ Q (t+j)=Q t := by
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      obtain ⟨atc,eq⟩ := ih (by omega) (by omega)
      have z : evenBit (t+j)=0 := by
        rcases bit_cases (t+j) with z|o
        · exact z
        · have big := hit_before safe high (n:=t+j) (by omega) (by omega) o
          linarith
      rw [Nat.add_succ,credit_step,z,if_neg (by decide : ¬(0:ℕ)=1),odd_equal z,eq]
      push_cast
      exact ⟨by omega,rfl⟩
  have past : t+c<T := by
    by_contra! h
    have eq := (go (T-t) (by omega) (by omega)).2
    rw [show t+(T-t)=T by omega] at eq
    linarith
  obtain ⟨c0,eq⟩ := go c le_rfl (by omega)
  exact ⟨past,by omega,eq⟩

private theorem inside {u T : ℕ} (start : u≤T) (stop : T≤u+3*(plateauOrder u/3))
    (zero : credit u 8=0)
    (low : f u≤9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder u/3)) : Q T≤9/19+4/81 := by
  let k := plateauOrder u/3
  have ends (j : ℕ) (hj : j≤k) : Q (u+3*j)≤9/19+4/81 := by
    obtain ⟨z,eq⟩ := run_identity u j hj
    have w : weight (u+3*j)=1 := by simp [weight,z,zero]
    change weight (u+3*j)*f (u+3*j)≤9/19+4/81
    rw [w,one_mul]
    have split : (8/27:ℝ)^k=(8/27:ℝ)^j*(8/27:ℝ)^(k-j) := by rw [←pow_add,show j+(k-j)=k by omega]
    have p : 0<(8/27:ℝ)^j := by positivity
    have bound : (8/27:ℝ)^(k-j)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have coeff := mul_le_mul_of_nonneg_left bound (show 0≤(8/27:ℝ)^j by positivity)
    change f u≤9/19+(4/81:ℝ)*(8/27:ℝ)^k at low
    rw [split] at low
    by_contra! bad
    have hi := mul_lt_mul_of_pos_left (show (4/81:ℝ)<f (u+3*j)-9/19 by linarith) p
    linarith
  let j := (T-u)/3
  have lo : u+3*j≤T := by dsimp [j]; omega
  have hi : T≤u+3*j+2 := by dsimp [j]; omega
  by_cases eq : T=u+3*j
  · rw [eq]
    apply ends
    change T≤u+3*k at stop
    omega
  have jk : j<k := by change T≤u+3*k at stop; omega
  obtain ⟨_,z1,z2⟩ := plateau_bits (s:=u) (j:=j) jk
  have a := odd_equal z1
  have b := odd_equal z2
  have last := ends (j+1) (by omega)
  rw [show u+3*(j+1)=u+3*j+3 by omega] at last
  rcases (show T=u+3*j+1 ∨ T=u+3*j+2 by omega) with e|e <;> rw [e] <;> linarith

/-- A single finite solvent checkpoint whose weighted residual exceeds the
    premium cap excludes the amplified halting trigger at every earlier time. -/
theorem checkpoint_excludes {T t c : ℕ} (le : t≤T) (hc : credit t 8=c)
    (safe : ∀ n≤T, 0≤credit n 8) (high : 9/19+1/6<weight T*f T) :
    9/19+(4/81:ℝ)*(8/27:ℝ)^(plateauOrder (t+c)/3)<weight t*f t := by
  change 9/19+1/6<Q T at high
  by_contra! low
  let u := t+c
  let k := plateauOrder u/3
  let v := u+3*k
  change Q t≤9/19+(4/81:ℝ)*(8/27:ℝ)^k at low
  have up : (8/27:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨past,c0,land⟩ := landing le hc safe high (by linarith)
  change u<T at past
  change credit u 8=0 at c0
  change Q u=Q t at land
  have w0 : weight u=1 := by simp [weight,c0]
  change weight u*f u=Q t at land
  rw [w0,one_mul] at land
  have low0 : f u≤9/19+(4/81:ℝ)*(8/27:ℝ)^k := by linarith
  have later : v<T := by
    by_contra! h
    have small := inside past.le h c0 low0
    linarith
  have cv : credit v 8=0 := ((run_identity u k le_rfl).1).trans c0
  have wv : weight v=1 := by simp [weight,cv]
  have base : Q v≤9/19+4/81 := inside (by dsimp [v]; omega) le_rfl c0 low0
  by_cases rem : plateauOrder u%3=0
  · have eq : order (state u)=plateauOrder u := by rw [state_eq]; rfl
    have out := (exit_even_iff (state u)).mpr (by simpa only [eq] using rem)
    rw [eq,←state_add,←bit_state] at out
    change evenBit v=0 at out
    have neg := safe (v+1) (by omega)
    rw [credit_step,out,cv] at neg
    norm_num at neg
  · obtain ⟨one,two⟩ := exit_bits rem
    change evenBit v=1 at one
    change evenBit (v+1)=1 ∨ evenBit (v+2)=1 at two
    have c1 : credit (v+1) 8=2 := by rw [credit_step,if_pos one,cv]; decide
    have step := even_step v one
    change 9/19-Q (v+1)=(27/8)*(9/19-Q v)+(9/8)*(weight v-1) at step
    rw [wv] at step
    have bound1 : Q (v+1)≤9/19+1/6 := by linarith
    rcases bit_cases (v+1) with z|o
    · have lt : v+1<T := by
        by_contra! bad
        have eq : v+1=T := by omega
        rw [eq] at bound1
        linarith
      have hit : evenBit (v+2)=1 := by omega
      have c2 : credit (v+2) 8=1 := by rw [show v+2=v+1+1 by omega,credit_step,z,c1]; decide
      have big := hit_before safe high (n:=v+2) (by omega) c2.ge hit
      have keep := odd_equal z
      linarith
    · have big := hit_before safe high (n:=v+1) (by omega) (by omega) o
      linarith

#print axioms checkpoint_excludes

end Antihydra.MahlerHaltingCheckpoint
