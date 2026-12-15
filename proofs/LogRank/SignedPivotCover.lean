import proofs.LogRank.SignedPivotLevels

/-! A positive intersection count taking the consecutive values t−1 and
t has a disjoint positive cover: a witness is its set of t active
indices. This includes a constant-one cell when t=0. -/

namespace LogRank.SignedPivotCover

open Finset SignedPivot

variable {X Y I : Type*} [Fintype I]

/-- A public cover index is a t-element set of original rectangle labels. -/
abbrev Index (I : Type*) [Fintype I] (t : ℕ) := ((univ : Finset I).powersetCard t : Type _)

@[simp] theorem index_card (I : Type*) [Fintype I] (t : ℕ) :
    Fintype.card (Index I t)=(Fintype.card I).choose t := by
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]

/-- Expanding all t-element intersections gives exactly choose(j,t)
positive witnesses when j original positive rectangles are active. -/
theorem expand (U : I→X→Bool) (V : I→Y→Bool) (t : ℕ) :
    ∃ (A : Index I t→X→Bool) (B : Index I t→Y→Bool),∀ x y,
      (hits A B x y).card = (hits U V x y).card.choose t := by
  classical
  let A (z : Index I t) (x : X) := decide (∀ i∈z.val,U i x=true)
  let B (z : Index I t) (y : Y) := decide (∀ i∈z.val,V i y=true)
  refine ⟨A,B,?_⟩
  intro x y
  let e := Function.Embedding.subtype (fun z : Finset I ↦ z∈(univ : Finset I).powersetCard t)
  have mapped : (hits A B x y).map e=(hits U V x y).powersetCard t := by
    ext z
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨a,b⟩ := (Finset.mem_filter.mp hw).2
      have left : ∀ i∈w.val,U i x=true := of_decide_eq_true a
      have right : ∀ i∈w.val,V i y=true := of_decide_eq_true b
      exact Finset.mem_powersetCard.mpr ⟨fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,left i hi,right i hi⟩,(Finset.mem_powersetCard.mp w.property).2⟩
    · intro h
      obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp h
      let w : Index I t := ⟨z,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩⟩
      have left (i) (hi : i∈z) := (Finset.mem_filter.mp (sub hi)).2.1
      have right (i) (hi : i∈z) := (Finset.mem_filter.mp (sub hi)).2.2
      exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,decide_eq_true left,decide_eq_true right⟩,rfl⟩
  simpa only [Finset.card_map,Finset.card_powersetCard] using congrArg Finset.card mapped

/-- A small mean residual weight guarantees a dense cell on which the
signed function has an exact disjoint positive rectangle cover. The
cover has choose(s,t) labels for s original rectangles. -/
theorem dense_on (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool)
    (P : Finset X) (Q : Finset Y) (k : ℕ)
    (binary : ∀ x∈P,∀ y∈Q,value R C neg x y=0 ∨ value R C neg x y=1)
    (small : mass R C neg P Q ≤ k*(P.card*Q.card)) :
    ∃ L⊆P,∃ S⊆Q,∃ t≤4*(k+1),
      P.card*Q.card≤(2*(2*k+3))^2*(L.card*S.card) ∧
      ∃ (A : Index I t→X→Bool) (B : Index I t→Y→Bool),
        ∀ x∈L,∀ y∈S,((hits A B x y).card:ℤ)=value R C neg x y := by
  obtain ⟨U,V,u,v,represent,weight⟩ := normalize R C neg P Q
  obtain ⟨L,hL,S,hS,t,ht,den,count⟩ := SignedPivotLevels.select_on (value R C neg)
    (fun x y ↦ (hits U V x y).card) u v represent P Q k binary (weight.trans_le small)
  obtain ⟨A,B,expand'⟩ := expand U V t
  refine ⟨L,hL,S,hS,t,ht,den,A,B,?_⟩
  intro x hx y hy
  have norm := count x hx y hy
  rw [expand']
  rcases binary x (hL hx) y (hS hy) with zero|one
  · have lt : (hits U V x y).card<t := by omega
    simp [zero,Nat.choose_eq_zero_of_lt lt]
  · have eq : (hits U V x y).card=t := by omega
    simp [one,eq]

theorem dense (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool)
    (binary : ∀ x y,value R C neg x y=0 ∨ value R C neg x y=1)
    (P : Finset X) (Q : Finset Y) (k : ℕ) (small : mass R C neg P Q ≤ k*(P.card*Q.card)) :
    ∃ L⊆P,∃ S⊆Q,∃ t≤4*(k+1),
      P.card*Q.card≤(2*(2*k+3))^2*(L.card*S.card) ∧
      ∃ (A : Index I t→X→Bool) (B : Index I t→Y→Bool),
        ∀ x∈L,∀ y∈S,((hits A B x y).card:ℤ)=value R C neg x y :=
  dense_on R C neg P Q k (fun x _ y _ ↦ binary x y) small

end LogRank.SignedPivotCover
