import proofs.LogRank.HammingRigidityCorners
import proofs.LogRank.BasisErrorPatterns

/-! Count distinct Boolean rows close to a low-rank matrix with arbitrary
field entries. Fixing the exceptional coordinates increases the rank of
the Boolean row family by at most the number of those coordinates. -/

namespace LogRank.ApproximateBinaryPatternCount

open Finset Matrix Submodule

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

/-- All rows in A agree with their approximants outside the prescribed set
S. Only the columns indexed by S can contribute to the error rank. -/
theorem fixed_support (M B : Matrix X Y K) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (distinct : Function.Injective M.row) (t : ℕ) (rank : B.rank≤t)
    (A : Finset X) (S : Finset Y) (agreement : ∀ x∈A,∀ y,y∉S → M x y=B x y) :
    A.card ≤ 2^(t+S.card) := by
  classical
  let M₀ := M.submatrix (Subtype.val : A → X) id
  let B₀ := B.submatrix (Subtype.val : A → X) id
  let C := B₀-M₀
  let cols (j : S) := C.col j.val
  let W := span K (Set.range cols)
  have spans : span K (Set.range C.col) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    by_cases h : y∈S
    · exact subset_span ⟨(⟨y,h⟩ : S),rfl⟩
    · have vanishes : C.col y=0 := by
        funext x
        change B x.val y-M x.val y=0
        exact sub_eq_zero.mpr (agreement x.val x.property y h).symm
      rw [vanishes]
      exact W.zero_mem
  have err : C.rank≤S.card := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono spans).trans (by simpa only [Fintype.card_coe] using finrank_range_le_card cols)
  have rankB : B₀.rank ≤ t := (IntegerRankReduction.submatrix_le B (Subtype.val : A→X) id).trans rank
  have rankM := HammingRigidityCorners.rank_sub_le B₀ C
  rw [show B₀-C=M₀ by simp [C]] at rankM
  have inj : Function.Injective M₀.row := fun _ _ h ↦ Subtype.ext (distinct h)
  have cnt := ProfileProtocol.card_rows (A:=M₀) (fun x y ↦ binary x.val y) inj
  simpa only [Fintype.card_coe] using cnt.trans (Nat.pow_le_pow_right (by decide) (rankM.trans (Nat.add_le_add rankB err)))

variable [DecidableEq K]

def errorMask (M B : Matrix X Y K) (x : X) : Finset Y := univ.filter (fun y ↦ M x y≠B x y)

def near (M B : Matrix X Y K) (e : ℕ) : Finset X := univ.filter (fun x ↦ (errorMask M B x).card≤e)

/-- Partition the near rows first by the number of errors, then by their
exact locations. There are binomially many choices at each weight. -/
theorem count (M B : Matrix X Y K) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (distinct : Function.Injective M.row) (t e : ℕ) (rank : B.rank≤t) :
    (near M B e).card ≤ 2^t * ∑ j∈range (e+1),(Fintype.card Y).choose j * 2^j := by
  classical
  let G := near M B e
  let layer (j : ℕ) := G.filter (fun x ↦ (errorMask M B x).card=j)
  have cap (j : ℕ) : (layer j).card ≤ 2^t*((Fintype.card Y).choose j*2^j) := by
    let candidates := (univ : Finset Y).powersetCard j
    let fiber (S : Finset Y) := (layer j).filter (fun x ↦ errorMask M B x=S)
    have each (S : Finset Y) (h : S ∈ candidates) : (fiber S).card ≤ 2^(t+j) := by
      rw [← (mem_powersetCard.mp h).2]
      apply fixed_support M B binary distinct t rank (fiber S) S
      intro x hx y hy
      by_cases eqn : M x y=B x y
      · exact eqn
      · apply False.elim (hy _)
        rw [← (mem_filter.mp hx).2]
        exact mem_filter.mpr ⟨mem_univ _,eqn⟩
    calc
      (layer j).card = ∑ S∈candidates,(fiber S).card := card_eq_sum_card_fiberwise
        (f:=errorMask M B) (fun x hx ↦ mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩)
      _ ≤ ∑ _S∈candidates,2^(t+j) := sum_le_sum each
      _ = _ := by simp [candidates,card_powersetCard,pow_add]; ring
  have partition : G.card = ∑ j∈range (e+1),(layer j).card := card_eq_sum_card_fiberwise
    (f:=fun x ↦ (errorMask M B x).card) (fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2))
  calc
    _ = _ := partition
    _ ≤ ∑ j∈range (e+1),2^t*((Fintype.card Y).choose j*2^j) := sum_le_sum (fun j _ ↦ cap j)
    _ = _ := (mul_sum ..).symm

/-- A coarser formula in terms of the standard Hamming-ball volume. -/
theorem coarse (M B : Matrix X Y K) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (distinct : Function.Injective M.row) (t e : ℕ) (rank : B.rank≤t) :
    (near M B e).card ≤ 2^(t+e)*BasisErrorPatterns.volume (Fintype.card Y) e := by
  apply (count M B binary distinct t e rank).trans
  have bound : (∑ j∈range (e+1),(Fintype.card Y).choose j*2^j) ≤
      (∑ j∈range (e+1),(Fintype.card Y).choose j*2^e) :=
    sum_le_sum (fun j hj ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))))
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^t) bound
    _ = _ := by rw [← sum_mul,pow_add,BasisErrorPatterns.volume]; ring

end LogRank.ApproximateBinaryPatternCount
