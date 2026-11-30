import proofs.LogRank.SignedPivot

/-! Integer offsets split into two nonnegative levels. A frequently
occurring small level on each side gives a dense cell on which the
positive intersection count is a fixed shift of the binary answer. -/

namespace LogRank.SignedPivotLevels

open Finset SignedPivot

private theorem level {X : Type*} (P : Finset X) (a : X→ℕ) (h : ℕ) (pos : 0<h)
    (small : ∑ x∈P,a x ≤ h*P.card) :
    ∃ i≤2*h,∃ L⊆P, P.card≤(2*(2*h+1))*L.card ∧ ∀ x∈L,a x=i := by
  classical
  let G := P.filter (fun x ↦ a x≤2*h)
  let B := P.filter (fun x ↦ ¬a x≤2*h)
  have partition : G.card+B.card=P.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have bad : (2*h)*B.card ≤ h*P.card := calc
    _ = ∑ _x∈B, 2*h := by simp [Nat.mul_comm]
    _ ≤ ∑ x∈B,a x := Finset.sum_le_sum (fun x hx ↦ by have e := (Finset.mem_filter.mp hx).2; omega)
    _ ≤ ∑ x∈P,a x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; omega)
    _ ≤ _ := small
  have twice : B.card*2≤P.card := Nat.le_of_mul_le_mul_right (c:=h) (by nlinarith) pos
  let bins := Finset.range (2*h+1)
  let L (i : ℕ) := G.filter (fun x ↦ a x=i)
  obtain ⟨i,hi,maximal⟩ := bins.exists_max_image (fun j ↦ (L j).card)
    (show bins.Nonempty from ⟨0,by simp [bins]⟩)
  have sum : G.card = ∑ j∈bins,(L j).card := Finset.card_eq_sum_card_fiberwise (fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2))
  have cap : G.card≤(2*h+1)*(L i).card := calc
    _ = _ := sum
    _ ≤ ∑ _j∈bins,(L i).card := Finset.sum_le_sum maximal
    _ = _ := by simp [bins]
  refine ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),L i,
    (Finset.filter_subset ..).trans (Finset.filter_subset ..),?_,fun _ hx ↦ (Finset.mem_filter.mp hx).2⟩
  calc
    _ ≤ 2*G.card := by omega
    _ ≤ 2*((2*h+1)*(L i).card) := Nat.mul_le_mul_left _ cap
    _ = _ := (Nat.mul_assoc ..).symm

variable {X Y : Type*}

/-- A dense rectangle with fixed nonnegative degree t. Its entries
satisfy count+1=M+t, including the case t=0. -/
theorem select_on (M : Matrix X Y ℤ) (J : X→Y→ℕ) (u : X→ℤ) (v : Y→ℤ)
    (represent : ∀ x y,(J x y:ℤ)=M x y+u x+v y)
    (P : Finset X) (Q : Finset Y) (k : ℕ)
    (binary : ∀ x∈P,∀ y∈Q,M x y=0 ∨ M x y=1)
    (small : ∑ x∈P,∑ y∈Q,J x y ≤ k*(P.card*Q.card)) :
    ∃ L⊆P,∃ S⊆Q,∃ t≤4*(k+1),
      P.card*Q.card ≤ (2*(2*k+3))^2*(L.card*S.card) ∧
      ∀ x∈L,∀ y∈S,(J x y:ℤ)+1=M x y+t := by
  classical
  by_cases pe : P.Nonempty
  · by_cases qe : Q.Nonempty
    · obtain ⟨y0,hy,minimal⟩ := Q.exists_min_image v qe
      let a (x : X) := (u x+v y0+1).toNat
      let b (y : Y) := (v y-v y0).toNat
      have ha (x : X) (inside : x∈P) : (a x:ℤ)=u x+v y0+1 := by
        apply Int.toNat_of_nonneg
        have e := represent x y0
        rcases binary x inside y0 hy with l|l <;> omega
      have hb (y : Y) (mem : y∈Q) : (b y:ℤ)=v y-v y0 :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (minimal y mem))
      have eqn (x : X) (inside : x∈P) (y : Y) (mem : y∈Q) :
          (J x y:ℤ)+1=M x y+((a x:ℕ):ℤ)+(b y:ℤ) := by rw [ha x inside,hb y mem,represent]; ring
      have le (x : X) (inside : x∈P) (y : Y) (mem : y∈Q) : a x+b y≤J x y+1 := by
        have e := eqn x inside y mem
        rcases binary x inside y mem with l|l <;> omega
      have avg : (∑ x∈P,a x)*Q.card + P.card*(∑ y∈Q,b y) ≤ (k+1)*(P.card*Q.card) := by
        calc
          _ = ∑ x∈P,∑ y∈Q,(a x+b y) := by
            simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,Nat.mul_comm]
          _ ≤ ∑ x∈P,∑ y∈Q,(J x y+1) :=
            Finset.sum_le_sum (fun x inside ↦ Finset.sum_le_sum (fun y mem ↦ le x inside y mem))
          _ = (∑ x∈P,∑ y∈Q,J x y)+P.card*Q.card := by simp [Finset.sum_add_distrib]
          _ ≤ _ := by nlinarith
      have left : ∑ x∈P,a x ≤ (k+1)*P.card :=
        Nat.le_of_mul_le_mul_right (c:=Q.card) (by rw [Nat.mul_assoc]; omega) (Finset.card_pos.mpr qe)
      have right : ∑ y∈Q,b y ≤ (k+1)*Q.card :=
        Nat.le_of_mul_le_mul_left (c:=P.card) (by rw [Nat.mul_left_comm]; omega) (Finset.card_pos.mpr pe)
      obtain ⟨i,hi,L,subL,denL,constantL⟩ := level P a (k+1) (by omega) left
      obtain ⟨j,hj,S,subS,denS,constantS⟩ := level Q b (k+1) (by omega) right
      refine ⟨L,subL,S,subS,i+j,by omega,?_,?_⟩
      · convert Nat.mul_le_mul denL denS using 1; ring
      · intro x hx y hy'
        rw [eqn x (subL hx) y (subS hy'),constantL x hx,constantS y hy',Nat.cast_add]
        ring
    · have empty := Finset.not_nonempty_iff_eq_empty.mp qe
      exact ⟨P,Finset.Subset.rfl,Q,Finset.Subset.rfl,0,Nat.zero_le _,by simp [empty],
        fun _ _ y hy ↦ False.elim (qe ⟨y,hy⟩)⟩
  · have empty := Finset.not_nonempty_iff_eq_empty.mp pe
    exact ⟨P,Finset.Subset.rfl,Q,Finset.Subset.rfl,0,Nat.zero_le _,by simp [empty],
      fun x hx ↦ False.elim (pe ⟨x,hx⟩)⟩

theorem select (M : Matrix X Y ℤ) (J : X→Y→ℕ) (u : X→ℤ) (v : Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (represent : ∀ x y,(J x y:ℤ)=M x y+u x+v y)
    (P : Finset X) (Q : Finset Y) (k : ℕ)
    (small : ∑ x∈P,∑ y∈Q,J x y ≤ k*(P.card*Q.card)) :
    ∃ L⊆P,∃ S⊆Q,∃ t≤4*(k+1),
      P.card*Q.card ≤ (2*(2*k+3))^2*(L.card*S.card) ∧
      ∀ x∈L,∀ y∈S,(J x y:ℤ)+1=M x y+t :=
  select_on M J u v represent P Q k (fun x _ y _ ↦ binary x y) small

end LogRank.SignedPivotLevels
