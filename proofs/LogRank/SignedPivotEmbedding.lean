import proofs.LogRank.SignedPivot

/-! An unambiguous positive cover can be rewritten so that its supplied
signed representation has high negative overlap but orientation cost at
most one on every restriction. -/

namespace LogRank.SignedPivotEmbedding

open Finset SignedPivot

variable {X Y I : Type*} [Fintype I]

def left (R : I→X→Bool) (j : Bool×I) (x : X) : Bool := if j.1 then !R j.2 x else true

def right (C : I→Y→Bool) (j : Bool×I) (y : Y) : Bool := C j.2 y

/-- Every original term equals a full-row positive term minus the same
column rectangle on the complementary rows. -/
theorem value_eq (R : I→X→Bool) (C : I→Y→Bool) (x : X) (y : Y) :
    value (left R) (right C) Prod.fst x y=((hits R C x y).card:ℤ) := by
  rw [value,Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib,hits,←Finset.sum_boole (α:=ℤ)]
  apply Finset.sum_congr rfl
  intro i _
  cases a : R i x <;> cases b : C i y <;> simp [left,right,flag,a,b]

private theorem unsigned_mass (R : I→X→Bool) (C : I→Y→Bool) (P : Finset X) (Q : Finset Y) :
    (∑ i,(P.filter (fun x ↦ R i x=true)).card*(Q.filter (fun y ↦ C i y=true)).card) =
      ∑ x∈P,∑ y∈Q,(hits R C x y).card := by
  let a (i : I) (x : X) := if R i x then (1:ℕ) else 0
  let b (i : I) (y : Y) := if C i y then (1:ℕ) else 0
  have term (x : X) (y : Y) : (hits R C x y).card = ∑ i,a i x*b i y := by
    trans ∑ i,if R i x=true ∧ C i y=true then (1:ℕ) else 0
    · simp [hits]
    · apply Finset.sum_congr rfl
      intro i _
      cases h : R i x <;> cases k : C i y <;> simp [a,b,h,k]
  symm
  simp_rw [term]
  calc
    _ = ∑ x∈P,∑ i,∑ y∈Q,a i x*b i y :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ i,∑ x∈P,∑ y∈Q,a i x*b i y := Finset.sum_comm
    _ = _ := by simp only [←Finset.mul_sum,←Finset.sum_mul,a,b,Finset.sum_boole,Nat.cast_id]

/-- The hereditary unnormalized pivot score is at most the number of
one-entries, hence at most the rectangle area. -/
theorem score (R : I→X→Bool) (C : I→Y→Bool) (unambiguous : ∀ x y,(hits R C x y).card≤1)
    (P : Finset X) (Q : Finset Y) :
    mass (left R) (right C) Prod.fst P Q ≤ P.card*Q.card := by
  rw [mass]
  calc
    _ ≤ ∑ j,weight (left R) (right C) Prod.fst P Q j false :=
      Finset.sum_le_sum (fun _ _ ↦ min_le_left ..)
    _ = ∑ i,(P.filter (fun x ↦ R i x=true)).card*(Q.filter (fun y ↦ C i y=true)).card := by
      simp [Fintype.sum_prod_type,Fintype.sum_bool,weight,left,right,colBit]
    _ = _ := unsigned_mass R C P Q
    _ ≤ ∑ _x∈P,∑ _y∈Q,1 :=
      Finset.sum_le_sum (fun x _ ↦ Finset.sum_le_sum (fun y _ ↦ unambiguous x y))
    _ = _ := by simp

/-- The columns consist of all singleton probes and one column of all
ones. Each row selects one original label. At the all-ones column the
supplied signed representation has n−1 active negative rectangles on
every row, and every restricted pivot score is at most its area. -/
theorem example_family (n : ℕ) :
    ∃ (R : Fin n→Fin n→Bool) (C : Fin n→Option (Fin n)→Bool),
      (∀ x y,(hits R C x y).card≤1) ∧
      (∀ P Q,mass (left R) (right C) Prod.fst P Q≤P.card*Q.card) ∧
      ∀ x : Fin n,(hits (fun i ↦ left R (true,i)) (fun i ↦ right C (true,i)) x none).card=n-1 := by
  classical
  let R (i x : Fin n) := decide (i=x)
  let C (i : Fin n) (y : Option (Fin n)) := decide (y=none ∨ y=some i)
  have one (x : Fin n) (y : Option (Fin n)) : (hits R C x y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (of_decide_eq_true (Finset.mem_filter.mp ha).2.1 : a=x).trans
      (of_decide_eq_true (Finset.mem_filter.mp hb).2.1 : b=x).symm
  refine ⟨R,C,one,score R C one,?_⟩
  intro x
  have miss : hits (fun i ↦ left R (true,i)) (fun i ↦ right C (true,i)) x none =
      (Finset.univ : Finset (Fin n)).erase x := by
    ext i
    simp [hits,left,right,R,C]
  rw [miss,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

end LogRank.SignedPivotEmbedding
