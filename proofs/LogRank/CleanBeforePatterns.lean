import proofs.LogRank.ApproximateBlockCorners

/-! Remove the exceptional rows of a spanning set of columns before
taking the most frequent row pattern. This charges each removed row
once, even when the row alphabet is large. -/

namespace LogRank.CleanBeforePatterns

open Finset Matrix

variable {X Y I K : Type*} [Fintype X] [Fintype Y] [Fintype I] [Field K]

private theorem popular {U V : Type*} [Fintype V] [Nonempty V]
    (P : Finset U) (f : U→V) :
    ∃ v : V,∃ L⊆P,(∀ x∈L,f x=v) ∧ P.card≤Fintype.card V*L.card := by
  classical
  let fiber (v : V) := P.filter (fun x ↦ f x=v)
  obtain ⟨v,_,best⟩ := univ.exists_max_image (fun j ↦ (fiber j).card) univ_nonempty
  refine ⟨v,fiber v,filter_subset ..,fun x hx ↦ (mem_filter.mp hx).2,?_⟩
  calc
    P.card = ∑ j,(fiber j).card :=
      card_eq_sum_card_fiberwise (s:=P) (t:=univ) (f:=f) (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ _ : V,(fiber v).card := sum_le_sum (fun j hj ↦ best j hj)
    _ = Fintype.card V*(fiber v).card := by simp

omit [Fintype Y] [Field K] in
/-- Any supplied profile-determining columns may be used, with arbitrary
column-specific errors and overlaps. The exact loss equals the cardinality
of their union in the size bound. -/
theorem weighted [DecidableEq X] {U J : Type*} [Fintype U] [Nonempty U] [Fintype J]
    (M : Matrix X Y K) (pat : X→U) (Q : Finset Y) (basis : J→Q)
    (E : Y→Finset X)
    (determines : ∀ x z,(∀ j,M x (basis j)=M z (basis j)) → ∀ y∈Q,M x y=M z y)
    (predict : ∀ j x,x∉E (basis j) → ∀ z,z∉E (basis j) → pat x=pat z →
      M x (basis j)=M z (basis j)) :
    ∃ L : Finset X,Fintype.card X≤Fintype.card U*L.card+
        (univ.biUnion (fun j ↦ E (basis j))).card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  let forbidden := univ.biUnion (fun j ↦ E (basis j))
  let good := univ \ forbidden
  obtain ⟨v,L,sub,one,large⟩ := popular good pat
  have cover : good.card+forbidden.card=Fintype.card X := by
    simpa only [good,card_univ] using card_sdiff_add_card_eq_card (subset_univ forbidden)
  refine ⟨L,by change Fintype.card X≤_+forbidden.card; omega,?_⟩
  have clean (x : X) (hx : x∈L) (j : J) : x∉E (basis j) := fun bad ↦
    (mem_sdiff.mp (sub hx)).2 (mem_biUnion.mpr ⟨j,mem_univ _,bad⟩)
  intro y hy x hx z hz
  exact determines x z (fun j ↦ predict j x (clean x hx j) z (clean z hz j)
    ((one x hx).trans (one z hz).symm)) y hy

variable {T : I→Type*} [∀ i,Fintype (T i)]

/-- Tagging columns with one block and at most e errors per column
yields a row-constant rectangle. The rank error is additive and
does not carry the multiplicative size of the row alphabet. -/
theorem corner [Nonempty I] [Nonempty X] (M : Matrix X Y K) (pat : ∀ i,X→T i)
    (tag : Y→I) (E : Y→Finset X) (e b t : ℕ)
    (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (errors : ∀ y,(E y).card≤e)
    (predict : ∀ y x,x∉E y → ∀ z,z∉E y → pat (tag y) x=pat (tag y) z → M x y=M z y) :
    ∃ L : Finset X,∃ Q : Finset Y,
      Fintype.card X≤t*L.card+M.rank*e ∧ Fintype.card Y≤b*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  obtain ⟨i,Q,_,tagged,denseQ⟩ := popular univ tag
  letI : Nonempty (T i) := Nonempty.map (pat i) inferInstance
  let C := M.submatrix id (fun y : Q ↦ y.val)
  let A := C.transpose
  have rank : A.rank≤M.rank := (Matrix.rank_transpose C).le.trans (IntegerRankReduction.submatrix_le M ..)
  obtain ⟨basis,spans⟩ := ProfileProtocol.spanning_rows A
  obtain ⟨L,mass,same⟩ := weighted M (pat i) Q basis E (by
    intro x z agree y hy
    let V : Submodule K (X→K) := LinearMap.eqLocus
      (LinearMap.proj (R:=K) (φ:=fun _ : X ↦ K) x) (LinearMap.proj z)
    exact spans V (fun j ↦ agree j) ⟨y,hy⟩) (by
    intro j x hx z hz one
    apply predict _ x hx z hz
    rwa [tagged _ (basis j).property])
  have loss : (univ.biUnion (fun j ↦ E (basis j))).card≤M.rank*e := calc
    _ ≤ ∑ j : Fin A.rank,(E (basis j)).card := card_biUnion_le
    _ ≤ ∑ _ : Fin A.rank,e := sum_le_sum (fun j _ ↦ errors _)
    _ = A.rank*e := by simp
    _ ≤ M.rank*e := Nat.mul_le_mul_right _ rank
  refine ⟨L,Q,mass.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (patterns i)) loss),?_,same⟩
  simpa only [card_univ] using denseQ.trans (Nat.mul_le_mul_right _ blocks)

/-- A factor-two row loss costs a budget 2 r e ≤ N, independent of
the number of possible patterns. -/
theorem half [Nonempty I] [Nonempty X] (M : Matrix X Y K) (pat : ∀ i,X→T i)
    (tag : Y→I) (E : Y→Finset X) (e b t : ℕ)
    (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (errors : ∀ y,(E y).card≤e)
    (predict : ∀ y x,x∉E y → ∀ z,z∉E y → pat (tag y) x=pat (tag y) z → M x y=M z y)
    (budget : 2*M.rank*e≤Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,
      Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤b*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  obtain ⟨L,Q,denseL,denseQ,same⟩ := corner M pat tag E e b t blocks patterns errors predict
  rw [Nat.mul_assoc] at budget
  exact ⟨L,Q,by rw [Nat.mul_assoc]; omega,denseQ,same⟩

end LogRank.CleanBeforePatterns
