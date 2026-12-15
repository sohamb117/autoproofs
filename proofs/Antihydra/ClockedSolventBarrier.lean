import proofs.Antihydra.ClockedWidthBarrier
import proofs.Antihydra.GenerationRareResidues

namespace Antihydra.ClockedSolventBarrier

open ClockedWidthBarrier GenerationRareResidues GenerationLastExit

set_option maxRecDepth 16000
open private height_floor from proofs.Antihydra.Proof
open private add_steps from proofs.Antihydra.PrefixCertificate
open private split_twos tune from proofs.Antihydra.PolynomialInvariant
open private mem_of_credit from proofs.Antihydra.GenerationRareResidues

/-- Closure is required only for enabled rounds whose resulting credit is
nonnegative. The clock begins at an arbitrary fixed genuine checkpoint T. -/
def SolventClosed (I : ℕ → ℕ → ℤ → Prop) (T : ℕ) : Prop := ∀ n x c, T≤n →
  I n x c → 0≤c → 0≤c+(if x%2=0 then 2 else -1) →
  I (n+1) (3*x/2) (c+if x%2=0 then 2 else -1)

private theorem advance {I T} (closed : SolventClosed I T) {n x c}
    (late : T≤n) (mem : I n x c) (k : ℕ)
    (safe : ∀ i≤k, 0≤c+credit i x) : I (n+k) (height k x) (c+credit k x) := by
  induction k with
  | zero => simpa [credit,height] using mem
  | succ k ih =>
    have next := safe (k+1) le_rfl
    rw [credit] at next
    have h := closed (n+k) (height k x) (c+credit k x) (by omega)
      (ih fun i le => safe i (by omega)) (safe k (by omega)) (by omega)
    simpa only [Nat.add_succ,height,credit,Int.add_assoc] using h

private theorem real_member {I T} (closed : SolventClosed I T)
    (start : I T (height T 8) (credit T 8)) {n : ℕ} (late : T≤n)
    (safe : ∀ i : ℕ, (T ≤ i) → (i≤n) → 0≤credit i 8) : I n (height n 8) (credit n 8) := by
  have eq : T+(n-T)=n := by omega
  have a := advance closed (n:=T) le_rfl start (n-T) (by
    intro i bound
    rw [←(add_steps T i 8).2]
    exact safe _ (by omega) (by omega))
  rwa [←(add_steps T (n-T) 8).1,←(add_steps T (n-T) 8).2,eq] at a

private theorem member_of_strict {s m k : ℕ}
    (under : 3*(evens (s+m)-evens s)<m) (capK : m≤3*k+3) :
    height s 8%2^m∈classes m k := by
  have identity := (add_steps s m 8).2
  rw [credit_eq_evens,credit_eq_evens] at identity
  push_cast at identity
  exact mem_of_credit (m:=m) (k:=k) (x:=height s 8) (by omega)

/-- The target is the actual half-million-round exceptional set from
GenerationRareResidues. Solvent-only closure is sufficient to imply
survival when this set is excluded on a single eligible row. -/
theorem solvent_of_certificate {I : ℕ → ℕ → ℤ → Prop} {w : ℕ}
    (lo : 500000≤w) (hi : w≤522585)
    (start : I 1048576 (height 1048576 8) (credit 1048576 8))
    (closed : SolventClosed I 1048576)
    (avoids : ∀ n x, 1048576≤n → I n x ((w:ℤ)-1) →
      x%2^500000∉classes 500000 166666) : ∀ n, 0≤credit n 8 := by
  intro j
  by_contra! fail
  let existsBad : ∃ n, credit n 8<0 := ⟨j,fail⟩
  let N := Nat.find existsBad
  have bad : credit N 8<0 := Nat.find_spec existsBad
  have earlier (n : ℕ) (pre : n<N) : 0≤credit n 8 := by
    have q := Nat.find_min existsBad pre
    omega
  have TN : 1048576<N := by
    by_contra! past
    exact SeedMillion.summary.1 ⟨N,past,bad⟩
  have step := credit_lower (N-1) 1 8
  rw [show N-1+1=N by omega] at step
  have prior := earlier (N-1) (by omega)
  have zero : credit N 8= -1 := by omega
  have fit : (w:ℤ)-1≤credit 1048576 8 := by rw [SeedMillion.summary.2];omega
  obtain ⟨late,room,level,decline⟩ := schedule TN.le fit (by omega) zero
  let s := last N w
  have im := real_member closed start (n:=s) late (fun i _ pre => earlier i (by change i≤last N w at pre;omega))
  change credit s 8=(w:ℤ)-1 at level
  rw [level] at im
  have under := decline 500000 (by decide) (by omega)
  exact avoids s (height s 8) late im
    (member_of_strict (s:=s) (m:=500000) (k:=166666) under (by decide))

private def Ray (I : ℕ → ℕ → ℤ → Prop) (T : ℕ) (c : ℤ) : Prop :=
  ∃ n a g : ℕ, T≤n ∧ 0<a ∧ g%2=1 ∧ ∀ t, I n (a+g*t) c

private theorem ray_step {I T c} (closed : SolventClosed I T) (ray : Ray I T c)
    {b : ℕ} (bit : b<2) (safe : 0≤c) (next : 0≤c+if b=0 then 2 else -1) :
    Ray I T (c+if b=0 then 2 else -1) := by
  obtain ⟨n,a,g,late,pos,odd,row⟩ := ray
  have pick : ∃ r : ℕ, (a+g*r)%2=b := by
    by_cases eq : a%2=b
    · exact ⟨0,by simpa using eq⟩
    · exact ⟨1,by simp only [Nat.mul_one];omega⟩
  obtain ⟨r,eq⟩ := pick
  refine ⟨n+1,3*(a+g*r)/2,3*g,by omega,by omega,by omega,?_⟩
  intro t
  have shape : a+g*(r+2*t)=a+g*r+2*(g*t) := by ring
  have parity : (a+g*(r+2*t))%2=b := by rw [shape,Nat.add_mul_mod_self_left,eq]
  have step := closed n (a+g*(r+2*t)) c late (row _) safe (by rwa [parity])
  have height_eq : 3*(a+g*(r+2*t))/2=3*(a+g*r)/2+3*g*t := by
    rw [shape,show 3*(a+g*r+2*(g*t))=3*(a+g*r)+2*(3*g*t) by ring]
    omega
  rwa [parity,height_eq] at step

private theorem reach_level {I T c} (closed : SolventClosed I T) (ray : Ray I T c)
    (cs : 0≤c) (z : ℤ) (zs : 0≤z) : Ray I T z := by
  have up {a : ℤ} (r : Ray I T a) (ok : 0≤a) : Ray I T (a+1) := by
    have x := ray_step closed r (b:=0) (by decide) ok (by simp;omega)
    have y := ray_step closed x (b:=1) (by decide) (by simp;omega) (by simp;omega)
    convert y using 1
    simp
    omega
  have down {a : ℤ} (r : Ray I T a) (ok : 0<a) : Ray I T (a-1) := by
    simpa using ray_step closed r (b:=1) (by decide) ok.le (by simp;omega)
  by_cases upcase : c≤z
  · obtain ⟨k,eq⟩ : ∃ k : ℕ, z=c+k := ⟨(z-c).toNat,by omega⟩
    rw [eq]
    clear eq upcase zs
    induction k with
    | zero => simpa using ray
    | succ k ih => simpa only [Nat.cast_succ,←Int.add_assoc] using up ih (by omega)
  · obtain ⟨k,eq⟩ : ∃ k : ℕ, z=c-k := ⟨(c-z).toNat,by omega⟩
    have run (j : ℕ) (cap : j≤k) : Ray I T (c-j) := by
      induction j with
      | zero => simpa using ray
      | succ j ih =>
        simpa only [Nat.cast_succ,←Int.sub_sub] using down (ih (by omega)) (by omega)
    rw [eq]
    exact run k le_rfl

private theorem prefix_lift (k x m t i : ℕ) (ik : i≤k) :
    credit i (x+2^k*m*t)=credit i x := by
  have eq : x+2^k*m*t=x+2^i*(2^(k-i)*m*t) := by
    rw [←mul_assoc,←mul_assoc,←pow_add,show i+(k-i)=k by omega]
  rw [eq,(lift i x _).2]

/-- The forward progression through a genuine late height cannot be
contained in that clock and credit row of a solvent-only barrier. -/
theorem genuine_no_ray {I : ℕ → ℕ → ℤ → Prop} {w n p : ℕ}
    (lo : 500000≤w) (hi : w≤522585)
    (start : I 1048576 (height 1048576 8) (credit 1048576 8))
    (closed : SolventClosed I 1048576)
    (avoids : ∀ n x, 1048576≤n → I n x ((w:ℤ)-1) → x%2^500000∉classes 500000 166666)
    (late : 1048576≤n) (pos : 0<p) :
    ∃ t, ¬ I n (height n 8+p*t) (credit n 8) := by
  by_contra! all
  have solvent := solvent_of_certificate lo hi start closed avoids
  let x := height n 8
  let c := credit n 8
  obtain ⟨k,m,rfl,mo⟩ := split_twos p pos
  have ray : Ray I 1048576 (c+credit k x) := by
    refine ⟨n+k,height k x,3^k*m,by omega,?_,by simp [Nat.mul_mod,Nat.pow_mod,mo],?_⟩
    · have back := (add_steps n k 8).1
      have base := (height_floor (n+k)).1
      dsimp [x]
      omega
    · intro t
      have take := advance closed late (all t) k (by
        intro i cap
        rw [prefix_lift k (height n 8) m t i cap,←(add_steps n i 8).2]
        exact solvent _)
      change I (n+k) (height k (x+2^k*m*t)) (c+credit k (x+2^k*m*t)) at take
      rw [Nat.mul_assoc (2^k) m t,(lift k x (m*t)).1,(lift k x (m*t)).2,←Nat.mul_assoc] at take
      exact take
  have fine : 0≤c+credit k x := by exact ((add_steps n k 8).2 ▸ solvent (n+k))
  obtain ⟨time,a,g,after,ap,godd,row⟩ := reach_level closed ray fine ((w:ℤ)-1) (by omega)
  obtain ⟨t,div⟩ := tune (a-1) g 500000 godd
  have form : a+g*t=(a-1+g*t)+1 := by omega
  have debt : credit 500000 (a+g*t)= -(500000:ℤ) := by
    rw [form]
    exact (PrefixCertificate.full_loss_iff _ _).2 div
  have rare : (a+g*t)%2^500000∈classes 500000 166666 :=
    mem_of_credit (m:=500000) (k:=166666) (x:=a+g*t) (by rw [debt];norm_num)
  exact avoids time (a+g*t) after (row t) rare

/-- Polynomial cutoffs in the clock and the absolute credit are
impossible even for the live, nonnegative path semantics. -/
theorem no_solvent_polynomial {I : ℕ → ℕ → ℤ → Prop} {w : ℕ}
    (lo : 500000≤w) (hi : w≤522585)
    (start : I 1048576 (height 1048576 8) (credit 1048576 8))
    (closed : SolventClosed I 1048576)
    (avoids : ∀ n x, 1048576≤n → I n x ((w:ℤ)-1) → x%2^500000∉classes 500000 166666)
    (K D : ℕ) :
    ¬ (∀ n c, 1048576≤n → ∃ p>0, ∀ x, K*(n+c.natAbs+1)^D<x →
        ∀ t, I n x c → I n (x+p*t) c) := by
  intro rows
  obtain ⟨n,late,large⟩ := arbitrarily_late K D 1048576
  have safe := solvent_of_certificate lo hi start closed avoids
  have state := real_member closed start late (fun i _ _ => safe i)
  obtain ⟨p,pos,stay⟩ := rows n (credit n 8) late
  obtain ⟨t,out⟩ := genuine_no_ray lo hi start closed avoids late pos
  exact out (stay (height n 8) large t state)

#print axioms solvent_of_certificate
#print axioms genuine_no_ray
#print axioms no_solvent_polynomial

end Antihydra.ClockedSolventBarrier
