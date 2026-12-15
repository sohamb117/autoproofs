import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! The incidence matrix of all k-subsets has exactly k nonzero entries
per row. A zero rectangle on half the columns loses an exponential factor
in k, while the real rank equals the number of columns. -/

namespace LogRank.HalfColumnSharpness

open Finset Matrix

abbrev Row (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)

def table (K : Type*) [Zero K] [One K] (n k : ℕ) : Matrix (Row n k) (Fin n) K :=
  fun x y ↦ if y∈x.val then 1 else 0

private theorem fixed_card {n k : ℕ} (x : Row n k) : x.val.card=k := (mem_powersetCard.mp x.property).2

theorem card_rows (n k : ℕ) : Fintype.card (Row n k) = n.choose k := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem support_row (K : Type*) [Zero K] [One K] [NeZero (1:K)] [DecidableEq K]
    (n k : ℕ) (x : Row n k) : (univ.filter (fun y ↦ table K n k x y≠0)).card = k := by
  have h : univ.filter (fun y ↦ table K n k x y≠0) = x.val := by
    ext y
    by_cases hy : y∈x.val <;> simp [table,hy]
  rw [h,fixed_card]

theorem support_total (K : Type*) [Zero K] [One K] [NeZero (1:K)] [DecidableEq K] (n k : ℕ) :
    (∑ x : Row n k, ∑ y, if table K n k x y=0 then (0:ℕ) else 1) = Fintype.card (Row n k)*k := by
  have row (x : Row n k) : (∑ y,if table K n k x y=0 then (0:ℕ) else 1) = k := by
    calc
      _ = ∑ y,if table K n k x y≠0 then (1:ℕ) else 0 := by simp
      _ = _ := by simpa only [sum_boole,Nat.cast_id] using support_row K n k x
  simp only [row,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

/-- The whole class of rows vanishing on Q attains the exact binomial count. -/
def avoiding (n k : ℕ) (Q : Finset (Fin n)) : Finset (Row n k) :=
  univ.filter (fun x ↦ Disjoint x.val Q)

theorem card_avoiding (n k : ℕ) (Q : Finset (Fin n)) : (avoiding n k Q).card = (n-Q.card).choose k := by
  let emb : Row n k ↪ Finset (Fin n) := Function.Embedding.subtype _
  have image : (avoiding n k Q).map emb = (univ \ Q).powersetCard k := by
    ext S
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      have dis := Finset.disjoint_left.mp (mem_filter.mp hx).2
      exact mem_powersetCard.mpr ⟨fun y hy ↦ mem_sdiff.mpr ⟨mem_univ _,dis hy⟩,fixed_card x⟩
    · intro h
      obtain ⟨sub,card⟩ := mem_powersetCard.mp h
      let x : Row n k := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,card⟩⟩
      have dis : Disjoint x.val Q := Finset.disjoint_left.mpr (fun y hy ↦ (mem_sdiff.mp (sub hy)).2)
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,dis⟩,rfl⟩
  rw [← card_map (f:=emb),image,card_powersetCard,card_sdiff (subset_univ _),card_univ,Fintype.card_fin]

theorem zero_rectangle (K : Type*) [Zero K] [One K] [NeZero (1:K)] (n k : ℕ)
    (L : Finset (Row n k)) (Q : Finset (Fin n)) (zero : ∀ x∈L,∀ y∈Q,table K n k x y=0) :
    L.card ≤ (n-Q.card).choose k := by
  rw [← card_avoiding]
  apply card_le_card
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _,Finset.disjoint_left.mpr ?_⟩
  intro y hy hQ
  have bad := zero x hx y hQ
  simp [table,hy] at bad

/-- Duplicating the ground set multiplies the count of k-subsets by at
least 2^k. The statement also covers the vanishing binomial coefficients. -/
theorem double_choose (m k : ℕ) : 2^k*m.choose k ≤ (2*m).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ratio : 2*(m-k) ≤ 2*m-k := by omega
    apply Nat.le_of_mul_le_mul_right (c:=k+1) _ (Nat.succ_pos k)
    calc
      2^(k+1)*m.choose (k+1)*(k+1) = 2^(k+1)*(m.choose (k+1)*(k+1)) := by ring
      _ = (2^k*m.choose k)*(2*(m-k)) := by rw [Nat.choose_succ_right_eq,pow_succ]; ring
      _ ≤ (2*m).choose k*(2*m-k) := Nat.mul_le_mul ih ratio
      _ = _ := (Nat.choose_succ_right_eq (2*m) k).symm

/-- Any zero rectangle retaining at least half the columns has row density
at most 2⁻ᵏ, with the sharper exact upper bound m.choose k. -/
theorem half_columns (K : Type*) [Zero K] [One K] [NeZero (1:K)] (m k : ℕ)
    (L : Finset (Row (2*m) k)) (Q : Finset (Fin (2*m))) (half : m≤Q.card)
    (zero : ∀ x∈L,∀ y∈Q,table K (2*m) k x y=0) :
    L.card≤m.choose k ∧ 2^k*L.card≤Fintype.card (Row (2*m) k) := by
  have cap := (zero_rectangle K (2*m) k L Q zero).trans (Nat.choose_le_choose k (show 2*m-Q.card ≤ m by omega))
  exact ⟨cap,(Nat.mul_le_mul_left _ cap).trans ((double_choose m k).trans_eq (card_rows ..).symm)⟩

/-- All columns are linearly independent over every field of characteristic
zero for 0 < k < n. Swapping a single coordinate forces all coefficients of
a dependence to coincide; a k-subset then forces their common value to zero. -/
theorem rank_eq (K : Type*) [Field K] [CharZero K] (n k : ℕ) (positive : 0<k) (proper : k<n) :
    (table K n k).rank=n := by
  classical
  let M := table K n k
  have indep : LinearIndependent K M.col := by
    rw [Fintype.linearIndependent_iff]
    intro c dep i
    have sumzero (S : Finset (Fin n)) (size : S.card=k) : ∑ j∈S,c j = 0 := by
      let x : Row n k := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,size⟩⟩
      have h := congrFun dep x
      change (∑ j,c j • M.col j) x=0 at h
      simpa [M,x,Matrix.col,table,Finset.sum_apply,smul_eq_mul,mul_ite] using h
    have uniform (j : Fin n) : c j=c i := by
      by_cases eqn : j=i
      · rw [eqn]
      let U := ((univ : Finset (Fin n)).erase i).erase j
      have hj : j∈(univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨eqn,mem_univ _⟩
      have cardU : U.card=n-1-1 := by simp only [U,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      obtain ⟨T,sub,hT⟩ := exists_subset_card_eq (s:=U) (n:=k-1) (by rw [cardU]; omega)
      have ni : i∉T := fun hi ↦ (mem_erase.mp (mem_erase.mp (sub hi)).2).1 rfl
      have nj : j∉T := fun h ↦ (mem_erase.mp (sub h)).1 rfl
      have a := sumzero (insert i T) (by rw [card_insert_of_not_mem ni,hT]; omega)
      have b := sumzero (insert j T) (by rw [card_insert_of_not_mem nj,hT]; omega)
      rw [sum_insert ni] at a
      rw [sum_insert nj] at b
      exact add_right_cancel (b.trans a.symm)
    obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=k) (by simpa using proper.le)
    have z := sumzero S hs
    rw [sum_congr rfl (fun j _ ↦ uniform j),sum_const,hs,nsmul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast (Nat.ne_of_gt positive))
  have rk := LinearIndependent.rank_matrix (M:=M.transpose) indep
  rw [Matrix.rank_transpose,Fintype.card_fin] at rk
  exact rk

end LogRank.HalfColumnSharpness
