import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Double-counting exceptions on basis coordinates leaves a large class
with a common label and a common sparse error mask. -/

namespace LogRank.BasisErrorPatterns

open Finset

/-- Number of binary masks of weight at most k on q coordinates. -/
def volume (q k : ℕ) := ∑ s ∈ range (k+1), q.choose s

theorem volume_mono {q r : ℕ} (qr : q ≤ r) (k : ℕ) : volume q k ≤ volume r k :=
  sum_le_sum (fun s _ ↦ Nat.choose_le_choose s qr)

theorem volume_le (q k : ℕ) : volume q k ≤ (q+1)^k := by
  induction k with
  | zero => simp [volume]
  | succ k ih =>
    have term : q.choose k ≤ volume q k := single_le_sum (f:=q.choose) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k))
    have next : q.choose (k+1) ≤ volume q k*q := calc
      _ ≤ q.choose (k+1)*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ = q.choose k*(q-k) := Nat.choose_succ_right_eq q k
      _ ≤ _ := Nat.mul_le_mul term (Nat.sub_le q k)
    calc
      volume q (k+1) = volume q k + q.choose (k+1) := Finset.sum_range_succ ..
      _ ≤ volume q k * (q+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ (q+1)^(k+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

variable {X J T : Type*} [Fintype X] [Fintype J]

noncomputable def mask (E : J → Finset X) (x : X) : Finset J := by
  classical
  exact univ.filter (fun j ↦ x ∈ E j)

omit [Fintype X] in
@[simp] theorem mem_mask (E : J → Finset X) (x : X) (j : J) : j ∈ mask E x ↔ x ∈ E j := by
  classical
  simp [mask]

private theorem double_count (E : J → Finset X) : ∑ x, (mask E x).card = ∑ j, (E j).card := by
  classical
  calc
    _ = ∑ x, ∑ j, if x ∈ E j then 1 else 0 := by simp [mask]
    _ = ∑ j, ∑ x, if x ∈ E j then 1 else 0 := Finset.sum_comm
    _ = _ := by simp

/-- At least half of all rows have at most k exceptional coordinates. -/
theorem half (E : J → Finset X) (e k : ℕ) (errors : ∀ j, (E j).card ≤ e)
    (budget : 2*Fintype.card J*e ≤ (k+1)*Fintype.card X) :
    Fintype.card X ≤ 2*(univ.filter (fun x ↦ (mask E x).card ≤ k)).card := by
  classical
  let G := univ.filter (fun x ↦ (mask E x).card ≤ k)
  let B := univ.filter (fun x ↦ ¬(mask E x).card ≤ k)
  have partition : G.card+B.card=Fintype.card X := (filter_card_add_filter_neg_card_eq_card _).trans card_univ
  have cost : (k+1)*B.card ≤ Fintype.card J*e := calc
    _ = ∑ _x∈B,(k+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x∈B,(mask E x).card := sum_le_sum (fun x hx ↦ by have h := (mem_filter.mp hx).2; omega)
    _ ≤ ∑ x,(mask E x).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = ∑ j,(E j).card := double_count E
    _ ≤ ∑ _ : J,e := sum_le_sum (fun j _ ↦ errors j)
    _ = _ := by simp
  have twice : 2*B.card ≤ Fintype.card X := Nat.le_of_mul_le_mul_left (c:=k+1) (by nlinarith) (Nat.succ_pos k)
  change Fintype.card X ≤ 2*G.card
  omega

/-- Fix the label and exact mask simultaneously. The output includes every
exceptional coordinate, so predictors can distinguish a flipped bit. -/
theorem select [Fintype T] [Nonempty T] (p : X → T) (E : J → Finset X) (e k t : ℕ)
    (labels : Fintype.card T ≤ t) (errors : ∀ j, (E j).card ≤ e)
    (budget : 2*Fintype.card J*e ≤ (k+1)*Fintype.card X) :
    ∃ (v : T) (D : Finset J) (A : Finset X), D.card ≤ k ∧
      Fintype.card X ≤ 2*t*volume (Fintype.card J) k*A.card ∧
      ∀ x∈A, p x=v ∧ mask E x=D := by
  classical
  let G := univ.filter (fun x ↦ (mask E x).card ≤ k)
  let masks := (range (k+1)).biUnion (fun s ↦ (univ : Finset J).powersetCard s)
  have mem (D : Finset J) : D ∈ masks ↔ D.card ≤ k := by
    constructor
    · intro h
      obtain ⟨s,hs,hd⟩ := mem_biUnion.mp h
      rw [(mem_powersetCard.mp hd).2]
      exact Nat.le_of_lt_succ (mem_range.mp hs)
    · intro h
      exact mem_biUnion.mpr ⟨D.card,mem_range.mpr (Nat.lt_succ_of_le h),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have count : masks.card ≤ volume (Fintype.card J) k := by
    apply (card_biUnion_le (s:=range (k+1)) (t:=fun s ↦ (univ : Finset J).powersetCard s)).trans
    simp [volume,card_powersetCard]
  let bins := (univ : Finset T) ×ˢ masks
  let code (x : X) := (p x,mask E x)
  let fiber (v : T × Finset J) := G.filter (fun x ↦ code x=v)
  have bins_nonempty : bins.Nonempty := ⟨(Classical.choice inferInstance,∅),
    mem_product.mpr ⟨mem_univ _,(mem ∅).mpr (by simp)⟩⟩
  obtain ⟨v,hv,big⟩ := bins.exists_max_image (fun z ↦ (fiber z).card) bins_nonempty
  have mass : G.card ≤ bins.card*(fiber v).card := calc
    _ = ∑ z∈bins,(fiber z).card := card_eq_sum_card_fiberwise (fun x hx ↦
      mem_product.mpr ⟨mem_univ _,(mem _).mpr (mem_filter.mp hx).2⟩)
    _ ≤ ∑ _z∈bins,(fiber v).card := sum_le_sum big
    _ = _ := by simp
  have hbins : bins.card ≤ t*volume (Fintype.card J) k := by
    simpa only [bins,card_product,card_univ] using Nat.mul_le_mul labels count
  refine ⟨v.1,v.2,fiber v,(mem v.2).mp (mem_product.mp hv).2,?_,?_⟩
  · have h := (half E e k errors budget).trans (Nat.mul_le_mul_left 2 (mass.trans (Nat.mul_le_mul_right _ hbins)))
    simpa only [Nat.mul_assoc] using h
  · intro x hx
    exact ⟨congrArg Prod.fst (mem_filter.mp hx).2,congrArg Prod.snd (mem_filter.mp hx).2⟩

end LogRank.BasisErrorPatterns
