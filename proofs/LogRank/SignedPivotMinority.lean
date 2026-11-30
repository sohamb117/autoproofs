import proofs.LogRank.SignedPivotCover

/-! The two output conventions have complementary orientation costs.
Their sum measures the least frequent literal on either side, regardless
of the original rectangle sign. -/

namespace LogRank.SignedPivotMinority

open Finset SignedPivot SignedPivotCover

variable {X Y I : Type*} [Fintype I]

/-- For each coordinate choose the least frequent literal on either
system, scaled to the area of the product. -/
def minority (R : I→X→Bool) (C : I→Y→Bool) (P : Finset X) (Q : Finset Y) : ℕ :=
  ∑ i,min
    (min ((P.filter (fun x ↦ R i x=false)).card*Q.card) ((P.filter (fun x ↦ R i x=true)).card*Q.card))
    (min (P.card*(Q.filter (fun y ↦ C i y=false)).card) (P.card*(Q.filter (fun y ↦ C i y=true)).card))

private theorem algebra (a b c d : ℕ) :
    min (a*c) (b*d) + min (a*d) (b*c) =
      min (min (a*(c+d)) (b*(c+d))) (min ((a+b)*c) ((a+b)*d)) := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega

private theorem split {Z : Type*} (P : Finset Z) (b : Z→Bool) :
    (P.filter (fun x ↦ b x=false)).card+(P.filter (fun x ↦ b x=true)).card=P.card := by
  simpa only [Bool.not_eq_false] using Finset.filter_card_add_filter_neg_card_eq_card (s:=P) (fun x ↦ b x=false)

/-- Sign reversal interchanges the two possible relative polarities of
the factors. One of the orientation costs is at most half the minority cost. -/
theorem sum_of_opposites (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (P : Finset X) (Q : Finset Y) :
    mass R C neg P Q+mass R C (fun i ↦ !neg i) P Q=minority R C P Q := by
  rw [mass,mass,minority,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have eq := algebra ((P.filter (fun x ↦ R i x=false)).card) ((P.filter (fun x ↦ R i x=true)).card)
    ((Q.filter (fun y ↦ C i y=false)).card) ((Q.filter (fun y ↦ C i y=true)).card)
  rw [split,split] at eq
  cases h : neg i <;> simpa [weight,colBit,h,Nat.add_comm] using eq

/-- Give the complement a positive constant term and reverse the signs
of the original terms. The constant term has zero orientation cost. -/
private def extend {Z : Type*} (U : I→Z→Bool) : Option I→Z→Bool
  | none,_ => true
  | some i,x => U i x

private def reverse (neg : I→Bool) : Option I→Bool
  | none => false
  | some i => !neg i

private theorem reverse_value (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (x : X) (y : Y) :
    value (extend R) (extend C) (reverse neg) x y=1-value R C neg x y := by
  have sign (i : I) : (if !neg i then (-1:ℤ) else 1)*flag (R i x)*flag (C i y) =
      -((if neg i then (-1:ℤ) else 1)*flag (R i x)*flag (C i y)) := by
    cases neg i <;> simp
  simp only [value,Fintype.sum_option,extend,reverse,sign,Finset.sum_neg_distrib]
  simp [flag,sub_eq_add_neg]

private theorem reverse_cost (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (P : Finset X) (Q : Finset Y) :
    mass (extend R) (extend C) (reverse neg) P Q=mass R C (fun i ↦ !neg i) P Q := by
  classical
  simp [mass,Fintype.sum_option,extend,reverse,weight,colBit]

/-- A small asymmetric minority budget gives a dense exact disjoint
cover in one output color. The complement uses one extra constant label. -/
theorem dense_color_on (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool)
    (P : Finset X) (Q : Finset Y) (k : ℕ)
    (binary : ∀ x∈P,∀ y∈Q,value R C neg x y=0 ∨ value R C neg x y=1)
    (small : minority R C P Q≤2*(k*(P.card*Q.card))) :
    ∃ L⊆P,∃ S⊆Q,∃ t≤4*(k+1),
      P.card*Q.card≤(2*(2*k+3))^2*(L.card*S.card) ∧
      ((∃ (A : Index I t→X→Bool) (B : Index I t→Y→Bool),
        ∀ x∈L,∀ y∈S,((hits A B x y).card:ℤ)=value R C neg x y) ∨
       (∃ (A : Index (Option I) t→X→Bool) (B : Index (Option I) t→Y→Bool),
        ∀ x∈L,∀ y∈S,((hits A B x y).card:ℤ)=1-value R C neg x y)) := by
  rw [←sum_of_opposites R C neg] at small
  by_cases h : mass R C neg P Q≤k*(P.card*Q.card)
  · obtain ⟨L,hL,S,hS,t,ht,den,cover⟩ := dense_on R C neg P Q k binary h
    exact ⟨L,hL,S,hS,t,ht,den,Or.inl cover⟩
  · have low : mass (extend R) (extend C) (reverse neg) P Q≤k*(P.card*Q.card) := by
      rw [reverse_cost]
      omega
    have bin (x : X) (hx : x∈P) (y : Y) (hy : y∈Q) : value (extend R) (extend C) (reverse neg) x y=0 ∨
        value (extend R) (extend C) (reverse neg) x y=1 := by
      rw [reverse_value]
      rcases binary x hx y hy with h|h <;> omega
    obtain ⟨L,hL,S,hS,t,ht,den,A,B,cover⟩ := dense_on _ _ _ P Q k bin low
    exact ⟨L,hL,S,hS,t,ht,den,Or.inr ⟨A,B,fun x hx y hy ↦ (cover x hx y hy).trans (reverse_value ..)⟩⟩

end LogRank.SignedPivotMinority
