import proofs.LogRank.BasisErrorPatterns
import proofs.LogRank.ApproximateBlockCorners

/-! Predict the bits on spanning columns, then fix their exact discrepancy
mask on a large set of rows. Each mistaken binary output is determined by
the prediction and the fact that it was mistaken. -/

namespace LogRank.BasisProfileCorners

open Finset Matrix BasisErrorPatterns

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

omit [Fintype Y] in
/-- A predictor is obtained from any good representative of a pattern,
with a zero prediction when the pattern has no representative. -/
theorem basis {J T : Type*} [Fintype J] [Fintype T] [Nonempty T]
    (M : Matrix X Y K) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (p : X→T) (Q : Finset Y) (coord : J→Q) (E : J→Finset X) (e k t : ℕ)
    (labels : Fintype.card T≤t) (errors : ∀ j,(E j).card≤e)
    (determines : ∀ x z,(∀ j,M x (coord j)=M z (coord j)) → ∀ y∈Q,M x y=M z y)
    (predict : ∀ j x,x∉E j → ∀ z,z∉E j → p x=p z → M x (coord j)=M z (coord j))
    (budget : 2*Fintype.card J*e≤(k+1)*Fintype.card X) :
    ∃ L : Finset X,Fintype.card X≤2*t*volume (Fintype.card J) k*L.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  let pred (j : J) (u : T) : Prop := ∃ z,z∉E j ∧ p z=u ∧ M z (coord j)=1
  let D (j : J) := univ.filter (fun x ↦ ¬(M x (coord j)=1 ↔ pred j (p x)))
  have smaller (j : J) : D j ⊆ E j := by
    intro x hx
    by_contra good
    apply (mem_filter.mp hx).2
    constructor
    · intro h
      exact ⟨x,good,rfl,h⟩
    · rintro ⟨z,hz,pattern,one⟩
      exact (predict j x good z hz pattern.symm).trans one
  obtain ⟨u,S,L,_,size,agreement⟩ := select p D e k t labels
    (fun j ↦ (card_le_card (smaller j)).trans (errors j)) budget
  refine ⟨L,size,?_⟩
  intro y hy x hx z hz
  apply determines x z _ y hy
  intro j
  obtain ⟨px,mx⟩ := agreement x hx
  obtain ⟨pz,mz⟩ := agreement z hz
  have same : x∈D j ↔ z∈D j := by rw [← mem_mask D x j,← mem_mask D z j,mx,mz]
  simp only [D,mem_filter,mem_univ,true_and,px,pz] at same
  have bit : M x (coord j)=1 ↔ M z (coord j)=1 := by
    by_cases h : pred j u
    · have neg : (¬M x (coord j)=1) ↔ (¬M z (coord j)=1) := by simpa [h] using same
      exact ⟨fun hx ↦ by_contra (fun hz ↦ (neg.mpr hz) hx),fun hz ↦ by_contra (fun hx ↦ (neg.mp hx) hz)⟩
    · simpa [h] using same
  rcases binary x (coord j) with a|a <;> rcases binary z (coord j) with b|b <;> simp_all

/-- For a Boolean matrix of rank r, up to k exceptional basis coordinates
cost a Hamming ball of radius k. Each column may have its own error set. -/
theorem corner {I : Type*} [Fintype I] [Nonempty I] [Nonempty X]
    {T : I→Type*} [∀ i,Fintype (T i)]
    (M : Matrix X Y K) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (pat : ∀ i,X→T i) (tag : Y→I) (E : Y→Finset X) (e b t k : ℕ)
    (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t) (errors : ∀ y,(E y).card≤e)
    (predict : ∀ y x,x∉E y → ∀ z,z∉E y → pat (tag y) x=pat (tag y) z → M x y=M z y)
    (budget : 2*M.rank*e≤(k+1)*Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*volume M.rank k*L.card ∧
      Fintype.card Y≤b*Q.card ∧ ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  let group (i : I) := univ.filter (fun y ↦ tag y=i)
  obtain ⟨i,_,best⟩ := univ.exists_max_image (fun j ↦ (group j).card) univ_nonempty
  let Q := group i
  have inside (y : Q) : tag y.val=i := (mem_filter.mp y.property).2
  have dense : Fintype.card Y≤b*Q.card := calc
    _ = ∑ j,(group j).card := card_univ.symm.trans (card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
      (f:=tag) (fun _ _ ↦ mem_univ _))
    _ ≤ ∑ _j : I,Q.card := sum_le_sum best
    _ = Fintype.card I*Q.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ blocks
  let C := M.submatrix id (fun y : Q ↦ y.val)
  let A := C.transpose
  have rank : A.rank≤M.rank := (Matrix.rank_transpose C).le.trans (IntegerRankReduction.submatrix_le M ..)
  obtain ⟨coord,spans⟩ := ProfileProtocol.spanning_rows A
  letI : Nonempty (T i) := Nonempty.map (pat i) inferInstance
  have limited : 2*Fintype.card (Fin A.rank)*e≤(k+1)*Fintype.card X := by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 rank)).trans budget
  obtain ⟨L,mass,one⟩ := basis M binary (pat i) Q coord (fun j ↦ E (coord j).val) e k t (patterns i)
    (fun j ↦ errors _) (by
      intro x z agree y hy
      let V : Submodule K (X→K) := LinearMap.eqLocus
        (LinearMap.proj (R:=K) (φ:=fun _ : X ↦ K) x) (LinearMap.proj z)
      exact spans V (fun j ↦ agree j) ⟨y,hy⟩) (by
      intro j x hx z hz equal
      apply predict _ x hx z hz
      rwa [inside]) limited
  rw [Fintype.card_fin] at mass
  exact ⟨L,Q,mass.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (volume_mono rank k))),dense,one⟩

end LogRank.BasisProfileCorners
