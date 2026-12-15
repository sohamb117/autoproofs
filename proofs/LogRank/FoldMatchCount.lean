import proofs.LogRank.MultiplicativeFoldRank
import Mathlib.Data.Finset.Prod

/-! Count pairs of columns with a common pointwise product. On a set of
distinct nowhere-zero columns, each product class is a matching. -/

namespace LogRank.FoldMatchCount

open Finset Matrix MultiplicativeFoldRank

variable {I X Y K : Type*} [LinearOrder I] [Field K]

def pairs (s : Finset I) : Finset (I×I) := s.offDiag.filter (fun p ↦ p.1<p.2)

theorem twice_card_pairs (s : Finset I) : 2*(pairs s).card=s.card*(s.card-1) := by
  let T := s.offDiag.filter (fun p ↦ ¬p.1<p.2)
  have same : (pairs s).card=T.card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro p hp
      obtain ⟨mem,lt⟩ := mem_filter.mp hp
      obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp mem
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2,h1,ne.symm⟩,not_lt.mpr lt.le⟩
    · intro p hp
      obtain ⟨mem,ge⟩ := mem_filter.mp hp
      obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp mem
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2,h1,ne.symm⟩,lt_of_le_of_ne (le_of_not_gt ge) ne.symm⟩
    · intro _ _
      rfl
    · intro _ _
      rfl
  have total := filter_card_add_filter_neg_card_eq_card (s:=s.offDiag) (fun p ↦ p.1<p.2)
  change (pairs s).card+T.card=s.offDiag.card at total
  rw [←same,offDiag_card] at total
  simpa only [two_mul,Nat.mul_sub,Nat.mul_one] using total

def product (v : I→X→K) (p : I×I) : X→K := fun x ↦ v p.1 x*v p.2 x

noncomputable def products (s : Finset I) (v : I→X→K) : Finset (X→K) := by
  classical
  exact (pairs s).image (product v)

noncomputable def fiber (s : Finset I) (v : I→X→K) (χ : X→K) : Finset (I×I) := by
  classical
  exact (pairs s).filter (fun p ↦ product v p=χ)

/-- Some product occurs at least the average number of times among
unordered pairs. A total of H possible products suffices. -/
theorem popular (s : Finset I) (v : I→X→K) (h : 2≤s.card) (H : ℕ)
    (cap : (products s v).card≤H) :
    ∃ χ∈products s v,s.card*(s.card-1)≤2*H*(fiber s v χ).card := by
  classical
  have pos : 0<s.card*(s.card-1) := Nat.mul_pos (by omega) (by omega)
  have nonempty : (pairs s).Nonempty := card_pos.mp (by have := twice_card_pairs s; omega)
  have colors : (products s v).Nonempty := nonempty.image _
  obtain ⟨χ,hχ,best⟩ := (products s v).exists_max_image (fun z ↦ (fiber s v z).card) colors
  refine ⟨χ,hχ,?_⟩
  have tot : (pairs s).card=∑ z∈products s v,(fiber s v z).card :=
    card_eq_sum_card_fiberwise (f:=product v) (fun p hp ↦ mem_image_of_mem _ hp)
  have bound : (pairs s).card≤H*(fiber s v χ).card := calc
    _ = _ := tot
    _ ≤ ∑ _z∈products s v,(fiber s v χ).card := sum_le_sum best
    _ = (products s v).card*(fiber s v χ).card := by simp
    _ ≤ H*(fiber s v χ).card := Nat.mul_le_mul_right _ cap
  rw [←twice_card_pairs]
  exact (Nat.mul_le_mul_left 2 bound).trans_eq (Nat.mul_assoc ..).symm

/-- The sum of squared class sizes favors repeated products and remains
useful when many other products occur just once. -/
noncomputable def energy (s : Finset I) (v : I→X→K) :=
  ∑ χ∈products s v,(fiber s v χ).card^2

theorem energy_popular (s : Finset I) (v : I→X→K) (h : 2≤s.card) :
    ∃ χ∈products s v,energy s v≤(pairs s).card*(fiber s v χ).card := by
  classical
  obtain ⟨_,mem,_⟩ := popular s v h _ le_rfl
  obtain ⟨χ,hχ,best⟩ := (products s v).exists_max_image (fun z ↦ (fiber s v z).card) ⟨_,mem⟩
  refine ⟨χ,hχ,?_⟩
  have tot : (pairs s).card=∑ z∈products s v,(fiber s v z).card :=
    card_eq_sum_card_fiberwise (f:=product v) (fun p hp ↦ mem_image_of_mem _ hp)
  rw [tot,sum_mul]
  exact sum_le_sum fun z hz ↦ by rw [pow_two]; exact Nat.mul_le_mul_left _ (best z hz)

/-- The endpoints of all pairs in a single product class are distinct. -/
theorem endpoints (s : Finset I) (v : I→X→K) (distinct : Function.Injective v)
    (nz : ∀ i x,v i x≠0) (χ : X→K) :
    Function.Injective (Sum.elim (fun p : fiber s v χ ↦ p.val.1) (fun p : fiber s v χ ↦ p.val.2)) := by
  classical
  let F := fiber s v χ
  have eqn (p : F) (x : X) : v p.val.1 x*v p.val.2 x=χ x := congrFun (mem_filter.mp p.property).2 x
  have order (p : F) : p.val.1 < p.val.2 := (mem_filter.mp (mem_filter.mp p.property).1).2
  have cancel {a b c : I} (e : ∀ x,v a x*v b x=v a x*v c x) : b=c :=
    distinct (funext fun x ↦ mul_left_cancel₀ (nz a x) (e x))
  have ll (p q : F) (h : p.val.1=q.val.1) : p=q := by
    apply Subtype.ext
    apply Prod.ext h
    apply cancel (a:=p.val.1)
    intro x
    exact (eqn p x).trans (by rw [h]; exact (eqn q x).symm)
  have rr (p q : F) (h : p.val.2=q.val.2) : p=q := by
    apply Subtype.ext
    refine Prod.ext ?_ h
    apply cancel (a:=p.val.2)
    intro x
    rw [mul_comm (v p.val.2 x),eqn p x,h,mul_comm]
    exact (eqn q x).symm
  have lr (p q : F) (h : p.val.1=q.val.2) : False := by
    have other : p.val.2=q.val.1 := by
      apply cancel (a:=p.val.1)
      intro x
      rw [eqn p x,h,mul_comm]
      exact (eqn q x).symm
    exact (not_lt_of_ge (order p).le) (by rw [h,other]; exact order q)
  intro p q h
  cases p with
  | inl p =>
    cases q with
    | inl q => exact congrArg Sum.inl (ll p q h)
    | inr q => exact (lr p q h).elim
  | inr p =>
    cases q with
    | inl q => exact (lr q p h.symm).elim
    | inr q => exact congrArg Sum.inr (rr p q h)

/-- Index the two endpoints of an ordered representative as columns of M. -/
abbrev first {v : I→X→K} {s : Finset I} {χ : X→K} (f : I→Y) (p : fiber s v χ) : Y := f p.val.1

abbrev second {v : I→X→K} {s : Finset I} {χ : X→K} (f : I→Y) (p : fiber s v χ) : Y := f p.val.2

/-- A product class of k disjoint pairs in a linearly independent family
gains exactly k dimensions when the second endpoints are included. -/
theorem ranks [Fintype X] [Fintype Y] (M : Matrix X Y K) (f : I→Y)
    (indep : LinearIndependent K (fun i ↦ M.col (f i)))
    (nz : ∀ i x,M x (f i)≠0) (s : Finset I) (χ : X→K) :
    let F := fiber s (fun i ↦ M.col (f i)) χ
    let c : F→Y := first f
    let e : F→Y := second f
    (base M c).rank=F.card ∧ (paired M c e).rank=2*F.card := by
  classical
  let v := fun i ↦ M.col (f i)
  let F := fiber s v χ
  let left (p : F) := p.val.1
  let right (p : F) := p.val.2
  have both : Function.Injective (Sum.elim left right) := endpoints s v indep.injective nz χ
  have one : Function.Injective left := both.comp (Sum.inl_injective : Function.Injective (Sum.inl : F→F⊕F))
  have ib : LinearIndependent K (base M (first (s:=s) (v:=v) (χ:=χ) f)).col := indep.comp left one
  have ip : LinearIndependent K (paired M (first (s:=s) (v:=v) (χ:=χ) f) (second f)).col := by
    convert indep.comp (Sum.elim left right) both using 1
    funext z
    cases z <;> rfl
  constructor
  · rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card ib,Fintype.card_coe]
  · rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card ip,Fintype.card_sum,Fintype.card_coe,two_mul]

/-- Every matched column pair has multiplier χ when the selected
entries square to one. This includes arbitrary characteristic. -/
theorem relation (M : Matrix X Y K) (f : I→Y) (square : ∀ i x,M x (f i)*M x (f i)=1)
    (s : Finset I) (χ : X→K) (p : fiber s (fun i ↦ M.col (f i)) χ) (x : X) :
    M x (second f p)=χ x*M x (first f p) := by
  classical
  have h : M x (f p.val.1)*M x (f p.val.2)=χ x := congrFun (mem_filter.mp p.property).2 x
  rw [←h]
  change M x (f p.val.2)=(M x (f p.val.1)*M x (f p.val.2))*M x (f p.val.1)
  calc
    _ = (M x (f p.val.1)*M x (f p.val.1))*M x (f p.val.2) := by rw [square,one_mul]
    _ = _ := by ring

/-- Each product class of sign columns gives a binary-valued row query. -/
theorem sign_of_product (s : Finset I) (v : I→X→K)
    (sign : ∀ i x,v i x=1 ∨ v i x= -1) (χ : X→K) (member : χ∈products s v) (x : X) :
    χ x=1 ∨ χ x= -1 := by
  classical
  obtain ⟨p,_,rfl⟩ := mem_image.mp member
  rcases sign p.1 x with a|a <;> rcases sign p.2 x with b|b <;> simp [product,a,b]

/-- The product count of selected independent sign columns gives an
intrinsic bound on the rank reduction on every level of a single
selected product, regardless of the size of the level. -/
theorem popular_drop [Fintype X] [Fintype Y] [DecidableEq K] (M : Matrix X Y K) (f : I→Y)
    (indep : LinearIndependent K (fun i ↦ M.col (f i)))
    (square : ∀ i x,M x (f i)*M x (f i)=1) (s : Finset I) (large : 2≤s.card) (H : ℕ)
    (cap : (products s (fun i ↦ M.col (f i))).card≤H) :
    ∃ χ∈products s (fun i ↦ M.col (f i)),∀ b:K,
      2*H*(restricted M (cell χ b)).rank+s.card*(s.card-1)≤2*H*M.rank := by
  let v := fun i ↦ M.col (f i)
  obtain ⟨χ,hχ,size⟩ := popular s v large H cap
  obtain ⟨one,two⟩ := ranks M f indep (fun i x zero ↦ by simpa [zero] using square i x) s χ
  refine ⟨χ,hχ,?_⟩
  intro b
  have bound := rank_drop M χ (first (s:=s) (v:=v) (χ:=χ) f) (second f)
    (fun x p ↦ relation M f square s χ p x) b
  rw [one,two] at bound
  change (restricted M (cell χ b)).rank+2*(fiber s v χ).card≤M.rank+(fiber s v χ).card at bound
  have lost : (restricted M (cell χ b)).rank+(fiber s v χ).card≤M.rank := by omega
  exact (Nat.add_le_add_left size _).trans ((Nat.mul_add ..).symm ▸ Nat.mul_le_mul_left (2*H) lost)

end LogRank.FoldMatchCount
