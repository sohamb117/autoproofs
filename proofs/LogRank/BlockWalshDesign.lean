import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Walsh characters supply balanced, pairwise orthogonal masks from a
single binary seed. Different nonempty coordinate subsets label the blocks. -/

namespace LogRank.BlockWalshDesign

open Finset

/-- The integer sign of a Boolean mask. -/
def rad (b : Bool) : ℤ := if b then 1 else -1

variable {J : Type*} [Fintype J] [DecidableEq J]

private def factor (S : Finset J) (j : J) (b : Bool) : ℤ :=
  if j ∈ S then (if b then -1 else 1) else 1

private def walsh (S : Finset J) (z : J → Bool) : ℤ := ∏ j, factor S j (z j)

/-- The mask bit is true exactly when an even number of the seed's
chosen coordinates are true. -/
def mask (S : Finset J) (z : J → Bool) : Bool := decide (walsh S z = 1)

@[simp] private theorem rad_mask (S : Finset J) (z : J → Bool) :
    rad (mask S z) = walsh S z := by
  have unit (j : J) : (factor S j (z j))^2 = 1 := by
    by_cases m : j∈S <;> cases h : z j <;> simp [factor,m,h]
  have sq : (walsh S z)^2=1 := by
    simp only [walsh,←Finset.prod_pow,unit,Finset.prod_const_one]
  by_cases one : walsh S z=1
  · simp [mask,rad,one]
  · have neg : walsh S z= -1 := by
      have h : (walsh S z-1)*(walsh S z+1)=0 := by nlinarith
      rcases mul_eq_zero.mp h with e|e <;> omega
    simp [mask,rad,neg]

/-- Every nonempty parity is balanced across all seeds. -/
theorem balanced (S : Finset J) (ne : S.Nonempty) :
    ∑ z : J→Bool, rad (mask S z) = 0 := by
  obtain ⟨j,hj⟩ := ne
  simp only [rad_mask,walsh]
  rw [←Fintype.prod_sum]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Fintype.sum_bool,factor,hj])

/-- Different parities are orthogonal across all seeds. -/
theorem pairwise (S T : Finset J) (ne : S≠T) :
    ∑ z : J→Bool, rad (mask S z)*rad (mask T z) = 0 := by
  have diff : ∃ j,¬(j∈S ↔ j∈T) := by
    by_contra! h
    exact ne (Finset.ext h)
  obtain ⟨j,hj⟩ := diff
  simp only [rad_mask,walsh,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun k b ↦ factor S k b*factor T k b)]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  by_cases a : j∈S <;> by_cases b : j∈T <;> simp_all [Fintype.sum_bool,factor]

/-- An injective labelling by nonempty subsets of the coordinate set
gives simultaneous balanced and pairwise orthogonal mask columns. -/
theorem of_labels {I : Type*} (label : I ↪ Finset J) (live : ∀ i,(label i).Nonempty) :
    (∀ i,∑ z : J→Bool,rad (mask (label i) z)=0) ∧
    (∀ i j : I,i≠j → ∑ z : J→Bool,rad (mask (label i) z)*rad (mask (label j) z)=0) :=
  ⟨fun i ↦ balanced _ (live i),fun _ _ ne ↦ pairwise _ _ (label.injective.ne ne)⟩

/-- For b blocks, ceil(log₂(b+1)) seed bits suffice; the number of
seed words is at most 2(b+1), including b=0. -/
theorem sparse (I : Type*) [Fintype I] :
    ∃ h : ℕ, 2^h≤2*(Fintype.card I+1) ∧
      ∃ label : I ↪ Finset (Fin h), (∀ i,(label i).Nonempty) ∧
        (∀ i,∑ z : Fin h→Bool,rad (mask (label i) z)=0) ∧
        (∀ i j : I,i≠j → ∑ z : Fin h→Bool,rad (mask (label i) z)*rad (mask (label j) z)=0) := by
  classical
  let n := Fintype.card I
  let h := Nat.clog 2 (n+1)
  have enough : n+1≤2^h := Nat.le_pow_clog (by decide) _
  have bound : 2^h≤2*(n+1) := by
    by_cases small : n=0
    · simp [h,small]
    · have hp : 0<h := Nat.clog_pos (by decide) (by omega)
      have l : 2^h.pred<n+1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      rw [←Nat.succ_pred_eq_of_pos hp,pow_succ]
      omega
  let labels := (Finset.univ : Finset (Finset (Fin h))).erase ∅
  have all : Fintype.card labels=2^h-1 := by
    simp [labels,Finset.card_erase_of_mem]
  have fits : n≤Fintype.card labels := by omega
  let code : I ↪ labels := (Fintype.equivFin I).toEmbedding.trans
    ((Fin.castLEEmb fits).trans (Fintype.equivFin labels).symm.toEmbedding)
  let label : I ↪ Finset (Fin h) := code.trans (Function.Embedding.subtype (·∈labels))
  have nz (i : I) : (label i).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    exact (Finset.mem_erase.mp (code i).property).1
  exact ⟨h,bound,label,nz,of_labels label nz⟩

/-- On the seven nonempty labels in three coordinates, each mask selects at
least three labels. This design supplies no singleton splice. -/
theorem seven_no_singleton :
    ∀ z : Fin 3 → Bool, 3≤((Finset.univ : Finset (Finset (Fin 3))).filter
      (fun S ↦ S≠∅ ∧ mask S z=true)).card := by decide

end LogRank.BlockWalshDesign
