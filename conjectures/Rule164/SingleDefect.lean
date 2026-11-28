import conjectures.Rule164.Dynamics
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases

noncomputable section

namespace Autoproofs.Rule164
open Polynomial Finset
open scoped Polynomial

/-- Positions in a row of Pascal's triangle with coefficients reduced modulo two. -/
def row (n : ℕ) : (ZMod 2)[X] := (1+X)^n

def sensitivity (n : ℕ) := (row n).support.card

private def zcoeff (p : (ZMod 2)[X]) (i : ℤ) := if i<0 then 0 else p.coeff i.toNat

private theorem pascal (n : ℕ) (i : ℤ) :
    zcoeff (row (n+1)) i = zcoeff (row n) (i-1)+zcoeff (row n) i := by
  rw [show row (n+1)=row n + row n*X by simp [row,pow_succ,mul_add]]
  by_cases h : i<0
  · simp [zcoeff,h,show i-1<0 by omega]
  by_cases h₀ : i=0
  · subst i; simp [zcoeff]
  have j : i.toNat=(i-1).toNat+1 := by omega
  simp only [zcoeff,if_neg h,if_neg (show ¬i-1<0 by omega),coeff_add,j,coeff_mul_X,add_comm]

private theorem even_gate : ∀ a b : ZMod 2,
    gate (decide (a=0)) true (decide (b=0)) = decide (a+b=0) := by decide

def seed (j : ℤ) : Config := fun i => decide (i ≠ j)

private theorem pulse (t : ℕ) (j : ℤ) :
    (∀ k : ℤ, run (seed j) t (j-t+2*k)=decide (zcoeff (row t) k=0)) ∧
    (∀ k : ℤ, run (seed j) t (j-t+2*k+1)=true) := by
  induction t with
  | zero =>
    constructor <;> intro k
    · by_cases h : k<0
      · simp [run,seed,zcoeff,row,h,show j+2*k≠j by omega]
      by_cases e : k=0
      · simp [e,run,seed,zcoeff,row]
      · simp [run,seed,zcoeff,row,h,show k.toNat≠0 by omega,show j+2*k≠j by omega,coeff_one]
    · simp [run,seed,show j+2*k+1≠j by omega]
  | succ t ih =>
    obtain ⟨active,inactive⟩ := ih
    constructor <;> intro k
    · change gate _ _ _=_
      rw [show j-(↑(t+1):ℤ)+2*k-1 = j-t+2*(k-1) by push_cast; ring,
        show j-(↑(t+1):ℤ)+2*k = j-t+2*(k-1)+1 by push_cast; ring,
        show j-t+2*(k-1)+1+1=j-t+2*k by ring,active,inactive,active,even_gate,pascal]
    · change gate _ _ _=_
      rw [show j-(↑(t+1):ℤ)+2*k+1=j-t+2*k by push_cast; ring,
        show j-t+2*k-1=j-t+2*(k-1)+1 by ring,inactive,inactive]
      cases run (seed j) t (j-t+2*k) <;> rfl

private theorem row_degree (n : ℕ) : (row n).natDegree ≤ n := by
  have h := natDegree_pow_le (p := (1+X : (ZMod 2)[X])) (n := n)
  have eq : (1+X : (ZMod 2)[X]).natDegree=1 := by simpa [add_comm] using (natDegree_X_add_C (1 : ZMod 2))
  simpa [row,eq] using h

theorem seed_off_iff (t : ℕ) (j : ℤ) : run (seed j) t 0=false ↔
    ∃ k ∈ (row t).support, j=(t:ℤ)-2*(k:ℤ) := by
  obtain ⟨active,inactive⟩ := pulse t j
  constructor
  · intro h
    let k : ℤ := ((t:ℤ)-j)/2
    by_cases he : ((t:ℤ)-j)%2=0
    · specialize active k
      rw [show j-(t:ℤ)+2*k=0 by dsimp [k]; omega,h] at active
      have hn : zcoeff (row t) k≠0 := by simpa using active.symm
      have hk : 0≤k := by by_contra! e; simp [zcoeff,e] at hn
      exact ⟨k.toNat,mem_support_iff.mpr (by simpa [zcoeff,not_lt.mpr hk] using hn),by dsimp [k] at *; omega⟩
    · specialize inactive k
      rw [show j-(t:ℤ)+2*k+1=0 by dsimp [k]; omega,h] at inactive
      cases inactive
  · rintro ⟨k,hk,rfl⟩
    specialize active k
    rw [show (t:ℤ)-2*(k:ℤ)-t+2*k=0 by ring] at active
    simpa [zcoeff,mem_support_iff.mp hk] using active

def coneSites (t : ℕ) : Finset ℤ := Icc (-(t:ℤ)) t

theorem single_count (t : ℕ) :
    ((coneSites t).filter (fun j => run (seed j) t 0=false)).card = sensitivity t := by
  let e : ℕ ↪ ℤ := ⟨fun i => (t:ℤ)-2*(i:ℤ), by intro a b h; dsimp at h; omega⟩
  have eq : (coneSites t).filter (fun j => run (seed j) t 0=false)=(row t).support.map e := by
    ext j
    rw [mem_filter,mem_map,seed_off_iff]
    constructor
    · rintro ⟨_,k,hk,rfl⟩; exact ⟨k,hk,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      have h := (le_natDegree_of_mem_supp k hk).trans (row_degree t)
      exact ⟨mem_Icc.mpr ⟨by dsimp [e]; omega,by dsimp [e]; omega⟩,k,hk,rfl⟩
  rw [eq,card_map]; rfl

/-- A dyadic time jump produces two disjoint copies of the shorter Pascal row. -/
theorem sensitivity_jump (k s : ℕ) (h : s<2^k) : sensitivity (2^k+s)=2*sensitivity s := by
  let v := 2^k
  have poweq : row (v+s)=row s+row s*X^v := by
    simp only [row,v,pow_add,add_pow_char_pow,one_pow]
    ring
  let e : ℕ ↪ ℕ := ⟨fun i => i+v,by intro a b he; dsimp at he; omega⟩
  have small {i : ℕ} (hi : i ∈ (row s).support) : i<v :=
    (le_natDegree_of_mem_supp _ hi).trans_lt ((row_degree s).trans_lt h)
  have split : (row (v+s)).support = (row s).support ∪ (row s).support.map e := by
    ext i; rw [mem_union,mem_map,mem_support_iff, poweq,coeff_add,coeff_mul_X_pow']
    by_cases hi : v ≤ i
    · rw [if_pos hi,(not_not.mp (fun hn => (not_le_of_gt (small (mem_support_iff.mpr hn))) hi) : (row s).coeff i=0),zero_add]
      constructor
      · intro hx; exact Or.inr ⟨i-v,mem_support_iff.mpr hx,by dsimp [e]; omega⟩
      · rintro (hx | ⟨j,hj,rfl⟩)
        · exact False.elim ((not_le_of_gt (small hx)) hi)
        · simpa [e] using mem_support_iff.mp hj
    · rw [if_neg hi,add_zero]
      constructor
      · intro hx; exact Or.inl (mem_support_iff.mpr hx)
      · rintro (hx | ⟨j,_,rfl⟩)
        · exact mem_support_iff.mp hx
        · dsimp [e] at hi; omega
  have dis : Disjoint (row s).support ((row s).support.map e) := by
    apply disjoint_left.mpr
    intro i hi hm; obtain ⟨j,hj,rfl⟩ := mem_map.mp hm
    have lt := small hi
    dsimp [e] at lt
    omega
  change (row (v+s)).support.card=2*(row s).support.card
  rw [split,card_union_of_disjoint dis,card_map]; omega

theorem sensitivity_spike (k : ℕ) : sensitivity (2^k-1)=2^k := by
  induction k with
  | zero =>
    have eq : (1 : (ZMod 2)[X]).support={0} := by ext j; cases j <;> simp [mem_support_iff,coeff_one]
    simp [sensitivity,row,eq]
  | succ k ih =>
    have p : 0<2^k := by positivity
    rw [pow_succ,show 2^k*2-1=2^k+(2^k-1) by omega,sensitivity_jump _ _ (by omega),ih]
    omega

end Autoproofs.Rule164
