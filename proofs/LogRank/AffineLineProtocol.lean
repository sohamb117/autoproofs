import proofs.LogRank.AffineLineMatrix
import Mathlib.Data.Nat.Log

/-! Alice sends a line label. Bob returns an abscissa if his selected
points meet that line. Alice announces the mask bit at that abscissa. -/

namespace LogRank.AffineLineProtocol

open AffineLineMatrix UniversalCompletion TwoMessageProtocol

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def reply {A B : Finset (Line F)} (l : A) (y : Word F B) : Option F := by
  classical
  exact if h : ∃ u,embedding l.val u∈selected B y then some h.choose else none

private def answer (v : Option F) (mask : F → Bool) : Bool := v.elim false mask

omit [DecidableEq F] in
private theorem selected_at (A : Finset (Line F)) (x : Word F A) (u : F) :
    embedding x.1.val u∈selected A x ↔ x.2 u=true := by
  change slots A x.1 u ∈ (Finset.univ.filter (fun v ↦ x.2 v=true)).map (slots A x.1) ↔ _
  simp

private theorem correct (A B : Finset (Line F)) (disj : Disjoint A B) (x : Word F A) (y : Word F B) :
    matrix A B x y = if answer (reply x.1 y) x.2 then 1 else 0 := by
  classical
  let C := selected A x ∩ selected B y
  let candidate (u : F) := embedding x.1.val u∈selected B y
  have diff : x.1.val≠y.1.val := fun e ↦ Finset.disjoint_left.mp disj (e ▸ x.1.property) y.1.property
  have unique (u v : F) (hu : candidate u) (hv : candidate v) : u=v := by
    apply (embedding x.1.val).injective
    apply Finset.card_le_one.mp (inter_card_le_one _ _ diff)
    · exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,selected_subset _ _ hu⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,selected_subset _ _ hv⟩
  have intersects : C.Nonempty ↔ ∃ u,candidate u ∧ x.2 u=true := by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨left,right⟩ := Finset.mem_inter.mp hz
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp (selected_subset _ _ left)
      exact ⟨u,right,(selected_at A x u).mp left⟩
    · rintro ⟨u,hu,mask⟩
      exact ⟨_,Finset.mem_inter.mpr ⟨(selected_at _ _ _).mpr mask,hu⟩⟩
  have decoded : C.Nonempty ↔ answer (reply x.1 y) x.2=true := by
    rw [intersects]
    by_cases h : ∃ u,candidate u
    · have r : reply x.1 y=some h.choose := dif_pos h
      rw [r]
      constructor
      · rintro ⟨u,hu,bit⟩
        simpa only [answer,Option.elim,←unique u h.choose hu h.choose_spec] using bit
      · intro hbit
        exact ⟨_,h.choose_spec,hbit⟩
    · rw [show reply x.1 y=none from dif_neg h]
      simp only [answer,Option.elim,Bool.false_eq_true,iff_false]
      exact fun ⟨u,hu,_⟩ ↦ h ⟨u,hu⟩
  have val : matrix A B x y=(C.card:ℤ) := rfl
  rcases binary A B disj x y with zero|one
  · have empty : ¬C.Nonempty := by rw [←Finset.card_pos]; omega
    rw [zero,if_neg (fun h ↦ empty (decoded.mpr h))]
  · have nonempty : C.Nonempty := Finset.card_pos.mp (by omega)
    simp [one,decoded.mp nonempty]

/-- The response alphabet has only one symbol per abscissa plus a
no-intersection symbol. The output bit is public. -/
theorem protocol (A B : Finset (Line F)) (disj : Disjoint A B) (a b : ℕ)
    (first : A.card≤2^a) (second : Fintype.card F+1≤2^b) :
    ∃ p : Protocol (Word F A) (Word F B),p.cost≤a+b+1 ∧ ∀ x y,p.eval x y=matrix A B x y := by
  classical
  let tag (x : Word F A) := x.1
  apply compose (matrix A B) tag reply a b 1 (by simpa only [Fintype.card_coe] using first)
    (by simpa only [Fintype.card_option] using second)
  intro i j _ _
  let output : Protocol (RowCell tag i) (ColCell (reply (A:=A) (B:=B)) i j) :=
    .alice (fun x ↦ answer j x.val.2) (.leaf 1) (.leaf 0)
  refine ⟨output,le_rfl,?_⟩
  intro x y
  have rx : x.val.1=i := x.property
  have ry : reply i y.val=j := y.property
  change (if answer j x.val.2 then (1:ℤ) else 0) = matrix A B x.val y.val
  rw [correct A B disj,rx,ry]

/-- In a plane of order m, at most ceil(log₂ m²)+ceil(log₂(m+1))+1
bits suffice for any disjoint families, including parallel lines. -/
theorem logarithmic (A B : Finset (Line F)) (disj : Disjoint A B) :
    ∃ p : Protocol (Word F A) (Word F B),
      p.cost≤Nat.clog 2 ((Fintype.card F)^2)+Nat.clog 2 (Fintype.card F+1)+1 ∧
        ∀ x y,p.eval x y=matrix A B x y := by
  apply protocol A B disj
  · apply le_trans _ (Nat.le_pow_clog (by decide) _)
    simpa only [Fintype.card_prod,pow_two] using A.card_le_univ
  · exact Nat.le_pow_clog (by decide) _

end LogRank.AffineLineProtocol
