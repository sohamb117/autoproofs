import proofs.LogRank.VarianceBlockApprox

/-! When each output color is common, most rows cannot agree on
every block. The number of bad pairs then controls the approximation
error linearly, with no square-root loss. -/

namespace LogRank.BalancedBlockApprox

open Finset VarianceBlockApprox

variable {I X Z : Type*} [Fintype I] [Fintype X] [Nonempty I] [Nonempty X]

/-- A lower bound on the number of rows with a different observable
output from each anchor suffices. The output may take more than two
values. -/
theorem approximate {O : Type*} [DecidableEq O] (H : I→X→Z) (out : X→O) (q : ℕ)
    (factors : ∀ x a,(∀ i,H i x=H i a) → out x=out a)
    (spread : ∀ a,Fintype.card X≤q*(univ.filter (fun x ↦ out x≠out a)).card) :
    ∃ (a : X) (i : I) (E : Finset X),
      E.card≤((2*q+1)*badPairs H)/Fintype.card X ∧
      ∀ x∉E,∀ j,j≠i → H j x=H j a := by
  classical
  obtain ⟨a,i,E,v,anchor,extra,inside,charge,close⟩ := fiber_witness H
  let N := Fintype.card X
  let B := badPairs H
  let h := (neighbors H a).card
  let g := (changing H a).card
  have pos : 0<N := Fintype.card_pos
  have base : h*N≤B := (Nat.le_div_iff_mul_le pos).mp anchor
  have vN : v≤N := inside.trans (Finset.card_le_univ _)
  have coverage : univ.filter (fun x ↦ out x≠out a) ⊆ neighbors H a ∪ changing H a := by
    intro x hx
    by_cases bad : Bad H x a
    · exact Finset.mem_union_left _ ((mem_neighbors ..).mpr bad)
    · have differs : ∃ j,H j x≠H j a := by
        by_contra! same
        exact (Finset.mem_filter.mp hx).2 (factors x a same)
      exact Finset.mem_union_right _ ((mem_changing ..).mpr ⟨bad,differs⟩)
  have available : N≤q*(h+g) :=
    (spread a).trans (Nat.mul_le_mul_left _ ((Finset.card_le_card coverage).trans (Finset.card_union_le ..)))
  have hcost : v*h ≤ B := by simpa only [Nat.mul_comm] using (Nat.mul_le_mul_left h vN).trans base
  have gcost : v*g ≤ B := by simpa only [Nat.mul_comm] using charge
  refine ⟨a,i,E,(Nat.le_div_iff_mul_le pos).mpr ?_,close⟩
  calc
    E.card*N ≤ (h+v)*N := Nat.mul_le_mul_right _ extra
    _ = h*N+v*N := Nat.add_mul .. 
    _ ≤ B+v*(q*(h+g)) := Nat.add_le_add base (Nat.mul_le_mul_left _ available)
    _ = B+q*(v*h+v*g) := by ring
    _ ≤ B+q*(B+B) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add hcost gcost)) _
    _ = (2*q+1)*B := by ring

/-- For Boolean columns, both colors having at least N/q occurrences
provides the required spread at every anchor. -/
theorem column (H : I→X→ℤ) (out : X→ℤ) (c : ℤ) (q : ℕ)
    (binary : ∀ x,out x=0 ∨ out x=1) (decomp : ∀ x,out x=c+∑ i,H i x)
    (balance : ∀ b : Bool,Fintype.card X≤q*(univ.filter (fun x ↦ out x=if b then 1 else 0)).card) :
    ∃ (a : X) (i : I) (E : Finset X),
      E.card≤((2*q+1)*badPairs H)/Fintype.card X ∧
      ∀ x∉E,∀ j,j≠i → H j x=H j a := by
  apply approximate H out q (fun x a same ↦ by rw [decomp,decomp]; simp only [same])
  intro a
  rcases binary a with zero|one
  · apply (balance true).trans
    apply Nat.mul_le_mul_left _
    apply Finset.card_le_card
    intro x hx
    have eqn : out x=1 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  · apply (balance false).trans
    apply Nat.mul_le_mul_left _
    apply Finset.card_le_card
    intro x hx
    have eqn : out x=0 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

end LogRank.BalancedBlockApprox
