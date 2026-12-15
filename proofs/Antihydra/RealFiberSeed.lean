import proofs.Antihydra.RealFiberStream
import proofs.Antihydra.AcceleratedCriticalPeriods

namespace Antihydra.RealFiberSeed

open RealFiberCover RealFiberStream MahlerOrbit AcceleratedTerminalForest
open private list_balance from proofs.Antihydra.AcceleratedCriticalPeriods

private theorem head (s : ℕ) : (((height s 8%2==0).toNat:ℕ):ℝ)=3*f s-2*f (s+1) := by
  rw [←digit_fract]
  unfold p
  by_cases h : height s 8%2=0
  · simp [h]
  · have odd : height s 8%2=1 := by omega
    simp [odd]

theorem actual (s n : ℕ) : backward (block s n) (f (s+n))=f s := by
  induction n generalizing s with
  | zero => simp [block,backward]
  | succ n ih =>
    rw [block,backward,show s+(n+1)=s+1+n by omega,ih]
    linarith only [head s]

private def L := payload (block 0 36)
private def U := L+2^36

private theorem enclosure : (L:ℝ)<3^36*f 0 ∧ 3^36*f 0<(U:ℝ) := by
  have a := affine (block 0 36) (f 36)
  rw [show f 36=f (0+36) by rfl,actual,block_length] at a
  have h := interior 36
  change (3:ℝ)^36*f 0=(L:ℝ)+2^36*f 36 at a
  simp only [U,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  constructor <;> linarith

private def meets (n q : ℕ) : Bool :=
  decide (q*3^36<U*3^n ∧ L*3^n<(q+2^n)*3^36)

private def checks : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,n,q,e => !meets n q || decide (n≤3*e)
  | k+1,n,q,e => !meets n q || (decide (n≤3*e) &&
    checks k (n+1) (3*q) e && checks k (n+1) (3*q+2^n) (e+1))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem checked : checks 30 0 0 0=true := by decide +kernel

private theorem overlaps {n q : ℕ} {x : ℝ} (lo : 0<x) (hi : x<1)
    (eq : (3:ℝ)^n*f 0=(q:ℝ)+2^n*x) : meets n q=true := by
  have h := enclosure
  have p : 0<(3:ℝ)^n := by positivity
  have a : 0<(2:ℝ)^n := by positivity
  have b : 0<(3:ℝ)^36 := by positivity
  have lower : (q:ℝ)<3^n*f 0 := by nlinarith only [eq,mul_pos a lo]
  have upper : (3:ℝ)^n*f 0<q+2^n := by nlinarith only [eq,mul_lt_mul_of_pos_left hi a]
  have l : (q:ℝ)*3^36 < (U:ℝ)*3^n := by
    nlinarith only [mul_lt_mul_of_pos_right lower b,mul_lt_mul_of_pos_right h.2 p]
  have r : (L:ℝ)*3^n < ((q:ℝ)+2^n)*3^36 := by
    nlinarith only [mul_lt_mul_of_pos_right upper b,mul_lt_mul_of_pos_right h.1 p]
  apply decide_eq_true
  exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩

private theorem through (k : ℕ) {n q e : ℕ} (ok : checks k n q e=true)
    (w : List Bool) (within : w.length≤k) {z : ℝ} (lo : 0<z) (hi : z<1)
    (eq : (3:ℝ)^n*f 0=(q:ℝ)+2^n*backward w z) : n+w.length≤3*(e+w.count true) := by
  induction k generalizing n q e w with
  | zero =>
    have ew : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    have m := overlaps lo hi eq
    simpa [checks,m] using ok
  | succ k ih =>
    have range := backward_range w lo hi
    have m := overlaps range.1 range.2 eq
    have pass : (n≤3*e ∧ checks k (n+1) (3*q) e=true) ∧
        checks k (n+1) (3*q+2^n) (e+1)=true := by
      simpa [checks,m] using ok
    cases w with
    | nil => simpa using pass.1.1
    | cons b w =>
      have len : w.length≤k := by simpa only [List.length_cons,Nat.add_le_add_iff_right] using within
      have evo : (3:ℝ)^(n+1)*f 0=((3*q+2^n*b.toNat:ℕ):ℝ)+2^(n+1)*backward w z := by
        simp only [backward] at eq
        push_cast; rw [pow_succ,pow_succ]
        nlinarith only [congrArg (fun v : ℝ => 3*v) eq]
      cases b
      · simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at evo
        have r := ih pass.1.2 w len evo
        simpa [List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r
      · simp only [Bool.toNat_true,Nat.mul_one] at evo
        have r := ih pass.2 w len evo
        simpa [List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

theorem through_thirty (w : List Bool) (len : w.length≤30) {z : ℝ}
    (lo : 0<z) (hi : z<1) (same : backward w z=f 0) : w.length≤3*w.count true := by
  simpa using through 30 checked w len lo hi (by simpa using same.symm)

private def sample : List Bool := [true,true,true,false,true,true,true,true,false,false,false,
  false,false,true,false,false,false,false,true,false,false,false,false,false,true,false,false,false,false,false,false]

theorem first_real_failure :
    ∃ w : List Bool, w.length=31 ∧ w.count true=10 ∧ ∃ z : ℝ, 0<z ∧ z<1 ∧ backward w z=f 0 := by
  have len : sample.length=31 := by decide
  have within : 3^5*payload sample≤L ∧ U≤3^5*(payload sample+2^31) := by decide
  have h := enclosure
  have l : (payload sample:ℝ)<3^31*f 0 := by
    have a : (3:ℝ)^5*payload sample≤L := by exact_mod_cast within.1
    linarith only [a,h.1]
  have u : (3:ℝ)^31*f 0<payload sample+2^31 := by
    have a : (U:ℝ)≤3^5*((payload sample:ℝ)+2^31) := by exact_mod_cast within.2
    linarith only [a,h.2]
  let z := ((3:ℝ)^31*f 0-payload sample)/2^31
  have lo : 0<z := div_pos (sub_pos.mpr l) (by positivity)
  have hi : z<1 := by dsimp [z]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have a := affine sample z
  rw [len] at a
  have eq : (2:ℝ)^31*z=3^31*f 0-payload sample := by dsimp [z]; field_simp
  exact ⟨sample,len,by decide,z,lo,hi,by linarith only [a,eq]⟩

theorem actual_at_thirty_one : evens 31=17 := by decide

/-- The continuation can follow the genuine initial bits for any prescribed
    finite time and still share the very same initial real residual. -/
theorem after_any_true_prefix (s : ℕ) :
    ∃ (v : List Bool) (z : ℝ), 0<z ∧ z<1 ∧ backward (block 0 s++v) z=f 0 ∧
      3*(block 0 s++v).count true<(block 0 s++v).length := by
  obtain ⟨v,z,lo,hi,rest,neg⟩ := seed_real_failure s (3*(block 0 s).count true)
  refine ⟨v,z,lo,hi,?_,?_⟩
  · rw [backward_append,rest]
    simpa using actual 0 s
  · simp only [List.count_append,List.length_append]
    omega

private theorem four_enter :
    ∃ z : ℝ, 0<z ∧ z≤1/2 ∧ backward (List.replicate 4 true) z=f 0 := by
  have en := enclosure
  have pair : L=129708365315280969 ∧ U=129708434034757705 := by decide
  rw [pair.1,pair.2] at en
  norm_num at en
  let z := 1-(3/2:ℝ)^4*(1-f 0)
  refine ⟨z,by dsimp [z]; norm_num; linarith only [en.1],by dsimp [z]; norm_num; linarith only [en.2],?_⟩
  dsimp [z]
  norm_num [List.replicate_succ,backward]; ring

/-- All prefixes of the same sparse real continuation have 4·ones ≤ N+28. -/
theorem coherent_seed :
    ∃ (words : ℕ→List Bool) (res : ℕ→ℝ), ∀ m,
      let u := List.replicate 4 true++joinWords words m
      m≤u.length ∧ 0<res m ∧ res m<1 ∧ backward u (res m)=f 0 ∧
      ∀ k≤u.length, 4*(u.take k).count true≤k+28 := by
  obtain ⟨x,lo,hi,first⟩ := four_enter
  obtain ⟨words,res,stream⟩ := quarter_prefixes lo hi
  refine ⟨words,res,fun m => ?_⟩
  have h := stream m
  dsimp only at h ⊢
  refine ⟨by simp only [List.length_append,List.length_replicate]; omega,h.2.1,by linarith only [h.2.2.1],?_,?_⟩
  · rw [backward_append,h.2.2.2.1,first]
  · intro k hk
    rw [List.take_append_eq_append_take,List.length_replicate]
    by_cases short : k≤4
    · rw [Nat.sub_eq_zero_of_le short,List.take_zero,List.append_nil]
      have size := List.count_le_length (a:=true) (l:=(List.replicate 4 true).take k)
      rw [List.length_take,List.length_replicate,Nat.min_eq_left short] at size
      omega
    · rw [List.take_of_length_le (by simp; omega),List.count_append,List.count_replicate_self]
      simp only [List.length_append,List.length_replicate] at hk
      have tail := h.2.2.2.2 (k-4) (by omega)
      omega

/-- At a first failure the actual integer prefix has at least (N−88)/12
    ones at positions omitted by a same-residual quarter-density shadow. -/
theorem first_separates {N : ℕ} (failed : First N) :
    ∃ (w : List Bool) (z : ℝ), w.length=N ∧ 0<z ∧ z<1 ∧ backward w z=f 0 ∧
      4*w.count true≤N+28 ∧ N≤12*AcceleratedCriticalPeriods.extra (block 0 N) w+88 := by
  obtain ⟨words,res,stream⟩ := coherent_seed
  let u := List.replicate 4 true++joinWords words N
  have h := stream N
  change N≤u.length ∧ 0<res N ∧ res N<1 ∧ backward u (res N)=f 0 ∧
    ∀ k≤u.length, 4*(u.take k).count true≤k+28 at h
  let w := u.take N
  let z := backward (u.drop N) (res N)
  have len : w.length=N := by simp only [w,List.length_take,Nat.min_eq_left h.1]
  have small := h.2.2.2.2 N h.1
  change 4*w.count true≤N+28 at small
  have same : backward w z=f 0 := by
    dsimp [w,z]; rw [←backward_append,List.take_append_drop,h.2.2.2.1]
  have range := backward_range (u.drop N) h.2.1 h.2.2.1
  have c := block_count 0 N
  have en : evens 0=0 := rfl
  simp only [Nat.zero_add,en] at c
  have realCount := first_exact failed
  have l : (block 0 N).length=w.length := (block_length _ _).trans len.symm
  have bound := list_balance l
  exact ⟨w,z,len,range.1,range.2,same,small,by omega⟩

#print axioms coherent_seed
#print axioms first_separates
#print axioms after_any_true_prefix
#print axioms actual
#print axioms through_thirty
#print axioms first_real_failure
#print axioms actual_at_thirty_one

end Antihydra.RealFiberSeed
