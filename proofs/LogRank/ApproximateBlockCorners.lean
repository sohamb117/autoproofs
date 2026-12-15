import proofs.LogRank.ProfileProtocol
import proofs.LogRank.IntegerRankReduction
import Mathlib.Tactic

/-! Exact low-rank corners from columnwise approximate block lookup.
Restrict to a popular block and row pattern. To make all remaining
row profiles identical it suffices to remove the exceptional rows of
a basis of at most rank(M) columns. -/

namespace LogRank.ApproximateBlockCorners

open Finset Matrix

variable {X Y I K : Type*} [Fintype X] [Fintype Y] [Fintype I] [Field K]

private theorem largest {U V : Type*} [Fintype U] [Fintype V] [Nonempty V] (f : U→V) :
    ∃ v : V,∃ L : Finset U,(∀ x∈L,f x=v) ∧ Fintype.card U≤Fintype.card V*L.card := by
  classical
  let fiber (v : V) := univ.filter (fun x ↦ f x=v)
  obtain ⟨v,_,best⟩ := univ.exists_max_image (fun j ↦ (fiber j).card) univ_nonempty
  refine ⟨v,fiber v,fun x hx ↦ (mem_filter.mp hx).2,?_⟩
  have sum := card_eq_sum_card_fiberwise (s:=(univ:Finset U)) (t:=(univ:Finset V)) (f:=f)
    (fun _ _ ↦ mem_univ _)
  calc
    _ = ∑ j,(fiber j).card := by simpa [fiber] using sum
    _ ≤ ∑ _ : V,(fiber v).card := sum_le_sum (fun j hj ↦ best j hj)
    _ = _ := by simp

omit [Fintype I] in
/-- Cleaning the errors of the basis columns makes every remaining
column constant on L. The rank bound applies over any field. -/
theorem basis_clean (M : Matrix X Y K) (L : Finset X) (Q : Finset Y) (E : Y→Finset X)
    (e : ℕ) (small : ∀ y∈Q,(E y).card≤e)
    (same : ∀ y∈Q,∀ x∈L,x∉E y → ∀ z∈L,z∉E y → M x y=M z y) :
    ∃ S⊆L,L.card≤S.card+M.rank*e ∧ ∀ y∈Q,∀ x∈S,∀ z∈S,M x y=M z y := by
  classical
  let C := M.submatrix id (fun y : Q ↦ y.val)
  let A := C.transpose
  have rank : A.rank≤M.rank := (Matrix.rank_transpose C).le.trans (IntegerRankReduction.submatrix_le M ..)
  obtain ⟨basis,spans⟩ := ProfileProtocol.spanning_rows A
  let forbidden := univ.biUnion (fun j : Fin A.rank ↦ E (basis j).val)
  have cap : forbidden.card≤M.rank*e := calc
    _ ≤ ∑ j : Fin A.rank,(E (basis j).val).card := card_biUnion_le
    _ ≤ ∑ _ : Fin A.rank,e := sum_le_sum (fun _ _ ↦ small _ (basis _).property)
    _ = A.rank*e := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ rank
  refine ⟨L \ forbidden,sdiff_subset,?_,?_⟩
  · have h := card_sdiff_add_card_inter L forbidden
    have h' := card_le_card (inter_subset_right (s₁:=L) (s₂:=forbidden))
    omega
  · intro y hy x hx z hz
    let V : Submodule K (X→K) := LinearMap.eqLocus
      (LinearMap.proj (R:=K) (φ:=fun _ : X ↦ K) x) (LinearMap.proj z)
    have ok (j : Fin A.rank) : A.row (basis j)∈V := by
      apply same _ (basis j).property x (mem_sdiff.mp hx).1 _ z (mem_sdiff.mp hz).1
      · intro hit
        exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨j,mem_univ _,hit⟩)
      · intro hit
        exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,mem_univ _,hit⟩)
    exact spans V ok ⟨y,hy⟩

variable {T : I→Type*} [∀ i,Fintype (T i)]

/-- Each column chooses a block whose pattern predicts that column
outside at most e rows. Both sides of the resulting corner have explicit
density, and all retained rows agree on every retained column. -/
theorem corner [Nonempty I] [Nonempty X] (M : Matrix X Y K) (pat : ∀i,X→T i)
    (tag : Y→I) (E : Y→Finset X) (e b t : ℕ)
    (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (errors : ∀ y,(E y).card≤e)
    (predict : ∀ y x,x∉E y → ∀ z,z∉E y → pat (tag y) x=pat (tag y) z → M x y=M z y)
    (budget : 2*t*M.rank*e≤Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤b*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  obtain ⟨i,Q,tagged,denseQ⟩ := largest tag
  letI : Nonempty (T i) := Nonempty.map (pat i) inferInstance
  obtain ⟨u,P,one,denseP⟩ := largest (pat i)
  obtain ⟨L,_,cleaned,fixed⟩ := basis_clean M P Q E e (fun y _ ↦ errors y) (by
    intro y hy x hx goodx z hz goodz
    apply predict y x goodx z goodz
    rw [tagged y hy,one x hx,one z hz])
  have initial := denseP.trans (Nat.mul_le_mul_right _ (patterns i))
  have product := Nat.mul_le_mul_left t cleaned
  rw [Nat.mul_add] at product
  have double := Nat.mul_le_mul_left 2 (initial.trans product)
  rw [Nat.mul_add] at double
  have shift : 2*(t*(M.rank*e))=2*t*M.rank*e := by ring
  rw [shift] at double
  exact ⟨L,Q,by rw [Nat.mul_assoc]; omega,denseQ.trans (Nat.mul_le_mul_right _ blocks),fixed⟩

end LogRank.ApproximateBlockCorners
