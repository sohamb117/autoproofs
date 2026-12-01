import proofs.LogRank.NormalizedSignMoments
import Mathlib.Tactic

/-! The Boolean degree filtration of normalized sign columns agrees, in
every degree, with the ranks of products of exactly that many raw rows. -/

namespace LogRank.HigherSignMoments

open Matrix Finset Submodule BooleanMomentSpace NormalizedSignMoments

noncomputable section

variable {X Y : Type*}

/-- Repeated row labels are allowed. The unique empty product is 1. -/
def raw (S : Matrix X Y ℝ) (d : ℕ) : Matrix (Fin d → X) Y ℝ :=
  fun w y ↦ ∏ j, S (w j) y

abbrev productSpace (S : Matrix X Y ℝ) (d : ℕ) := span ℝ (Set.range (raw S d).row)

private def scaled (u : Y → ℝ) : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun f := u*f
  map_add' _ _ := mul_add ..
  map_smul' _ _ := mul_smul_comm ..

private theorem cons_raw (S : Matrix X Y ℝ) (x : X) {d : ℕ} (w : Fin d → X) :
    (raw S (d+1)).row (Fin.cons x w) = S.row x * (raw S d).row w := by
  funext y
  change (∏ j : Fin (d+1), S ((Fin.cons x w : Fin (d+1) → X) j) y) = _
  rw [Fin.prod_univ_succ]
  rfl

private theorem raw_step (S : Matrix X Y ℝ) (x : X) (d : ℕ) {v : Y → ℝ} (hv : v ∈ productSpace S d) :
    S.row x * v ∈ productSpace S (d+1) := by
  have incl : productSpace S d ≤ (productSpace S (d+1)).comap (scaled (S.row x)) := by
    apply span_le.mpr
    rintro _ ⟨w,rfl⟩
    change S.row x * (raw S d).row w ∈ productSpace S (d+1)
    rw [←cons_raw]
    exact subset_span ⟨_,rfl⟩
  exact incl hv

private theorem bit_step [DecidableEq X] (p : Y → Finset X) (x : X) (d : ℕ) {v : Y → ℝ}
    (hv : v ∈ degreeSpace p d) : mono p {x} * v ∈ degreeSpace p (d+1) := by
  have incl : degreeSpace p d ≤ (degreeSpace p (d+1)).comap (scaled (mono p {x})) := by
    apply span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    change mono p {x} * mono p s ∈ degreeSpace p (d+1)
    rw [←BooleanMomentSpace.union]
    apply BooleanMomentSpace.mem
    have bound := Finset.card_union_le ({x} : Finset X) s
    simp only [card_singleton] at bound
    omega
  exact incl hv

/-- A row spanning family suffices to generate every product space.
This applies to repeated rows, row bases and arbitrary generating sets. -/
theorem productSpace_mono {Z : Type*} (A : Matrix X Y ℝ) (B : Matrix Z Y ℝ)
    (spans : span ℝ (Set.range A.row) ≤ span ℝ (Set.range B.row)) (d : ℕ) :
    productSpace A d ≤ productSpace B d := by
  have step (k : ℕ) {r v : Y→ℝ} (hr : r ∈ span ℝ (Set.range B.row))
      (hv : v ∈ productSpace B k) : r*v ∈ productSpace B (k+1) := by
    apply Submodule.span_induction (p:=fun z _ ↦ z*v ∈ productSpace B (k+1)) _ _ _ _ hr
    · rintro _ ⟨z,rfl⟩
      exact raw_step B z k hv
    · simp
    · intro f g _ _ hf hg
      rw [add_mul]
      exact (productSpace B _).add_mem hf hg
    · intro a f _ hf
      rw [smul_mul_assoc]
      exact (productSpace B _).smul_mem a hf
  induction d with
  | zero =>
    apply span_le.mpr
    rintro _ ⟨w,rfl⟩
    have equal : (raw A 0).row w = (raw B 0).row (fun i ↦ i.elim0) := by
      ext y
      simp [raw,Matrix.row]
    rw [equal]
    exact subset_span ⟨_,rfl⟩
  | succ d ih =>
    apply span_le.mpr
    rintro _ ⟨w,rfl⟩
    let tail (j : Fin d) := w j.succ
    have decomposition : w=Fin.cons (w 0) tail := by ext j; cases j using Fin.cases <;> rfl
    rw [decomposition,cons_raw]
    exact step d (spans (subset_span ⟨w 0,rfl⟩)) (ih (subset_span ⟨tail,rfl⟩))

/-- The product rank depends only on the span of the original rows. -/
theorem rank_of_row_span {Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : Matrix X Y ℝ) (B : Matrix Z Y ℝ)
    (equal : span ℝ (Set.range A.row) = span ℝ (Set.range B.row)) (d : ℕ) :
    (raw A d).rank = (raw B d).rank := by
  classical
  have eqn := le_antisymm (productSpace_mono A B equal.le d) (productSpace_mono B A equal.ge d)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  change Module.finrank ℝ (productSpace A d) = Module.finrank ℝ (productSpace B d)
  rw [eqn]

def normalized (S : Matrix X Y ℝ) (x₀ : X) : Matrix X Y ℝ :=
  fun x y ↦ S x₀ y*S x y

variable [Fintype X]

private theorem bit_formula (S : Matrix X Y ℝ) (x₀ x : X) (signs : ∀ x y,(S x y)^2=1) :
    (normalized S x₀).row x = 1-(2:ℝ) • mono (points S x₀) {x} := by
  classical
  funext y
  have sq : (S x₀ y*S x y)^2=1 := by rw [mul_pow,signs,signs,one_mul]
  have cases : S x₀ y*S x y=1 ∨ S x₀ y*S x y= -1 := by
    have prod : (S x₀ y*S x y-1)*(S x₀ y*S x y+1)=0 := by nlinarith
    rcases mul_eq_zero.mp prod with h|h <;> [left;right] <;> linarith
  rcases cases with h|h <;> norm_num [normalized,Matrix.row,mono,points,profile,h,Matrix.col]

omit [Fintype X] in
/-- The normalized anchor is the constant sign. Thus inserting that row
pads a product by one degree without changing its values. -/
private theorem anchor (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1) :
    (normalized S x₀).row x₀=1 := by
  funext y
  exact (pow_two _).symm.trans (signs x₀ y)

/-- Raw products of the normalized rows span exactly the Boolean
monomials up to the given degree. -/
theorem normalized_space (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (d : ℕ) : productSpace (normalized S x₀) d = degreeSpace (points S x₀) d := by
  classical
  let N := normalized S x₀
  let p := points S x₀
  change productSpace N d=degreeSpace p d
  have pad (k : ℕ) {v : Y→ℝ} (hv : v∈productSpace N k) : v∈productSpace N (k+1) := by
    have move := raw_step N x₀ k hv
    rw [show N.row x₀=1 from anchor S x₀ signs,one_mul] at move
    exact move
  have grow (k : ℕ) : degreeSpace p k ≤ degreeSpace p (k+1) := by
    apply span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    exact BooleanMomentSpace.mem p s _ (by omega)
  induction d with
  | zero =>
    have raw_one (w : Fin 0 → X) : (raw N 0).row w=1 := by ext y; simp [raw,Matrix.row]
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨w,rfl⟩
      rw [raw_one,←BooleanMomentSpace.empty p]
      exact BooleanMomentSpace.mem _ _ _ (by simp)
    · apply span_le.mpr
      rintro _ ⟨s,hs,rfl⟩
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs),BooleanMomentSpace.empty,←raw_one (fun i ↦ i.elim0)]
      exact subset_span ⟨_,rfl⟩
  | succ d ih =>
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨w,rfl⟩
      let tail (i : Fin d) := w i.succ
      have small : (raw N d).row tail ∈ degreeSpace p d := ih ▸ subset_span ⟨tail,rfl⟩
      have relation : (raw N (d+1)).row w = (raw N d).row tail -
          (2:ℝ) • (mono p {w 0}*(raw N d).row tail) := by
        have decomposition : w=Fin.cons (w 0) tail := by ext i; cases i using Fin.cases <;> rfl
        conv_lhs => rw [decomposition,cons_raw,show N.row (w 0)=_ from bit_formula S x₀ (w 0) signs]
        rw [sub_mul,one_mul,smul_mul_assoc]
      rw [relation]
      exact (degreeSpace p (d+1)).sub_mem (grow d small) ((degreeSpace p (d+1)).smul_mem _ (bit_step p _ d small))
    · apply span_le.mpr
      rintro _ ⟨s,hs,rfl⟩
      by_cases e:s=∅
      · subst s
        exact pad d (ih.symm ▸ BooleanMomentSpace.mem _ ∅ d (by simp))
      · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr e
        let t := s.erase x
        have ht : t.card ≤ d := by have := card_erase_add_one hx; dsimp [t]; omega
        have small : mono p t ∈ productSpace N d := ih.symm ▸ BooleanMomentSpace.mem _ _ _ ht
        have formula : mono p s = (1/2:ℝ) • (mono p t-N.row x*mono p t) := by
          have uni : s={x}∪t := by
            calc s=insert x t := (insert_erase hx).symm
                 _=_ := by ext y; simp
          rw [uni,BooleanMomentSpace.union,show N.row x=_ from bit_formula S x₀ x signs]
          ext y
          change mono p {x} y * mono p t y = (1/2:ℝ)*(mono p t y-(1-2*mono p {x} y)*mono p t y)
          ring
        rw [formula]
        exact (productSpace N (d+1)).smul_mem _ ((productSpace N (d+1)).sub_mem (pad d small) (raw_step N x d small))

/-- Normalizing every row multiplies each d-fold product by the same
everywhere nonzero function, the d-th power of the anchor row. -/
theorem degree_rank [Fintype Y] (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (d : ℕ) : Module.finrank ℝ (degreeSpace (points S x₀) d) = (raw S d).rank := by
  classical
  let T := scaled ((S.row x₀)^d)
  have same (w : Fin d → X) : (raw (normalized S x₀) d).row w = T ((raw S d).row w) := by
    funext y
    change (∏ j, (S x₀ y*S (w j) y)) = (S x₀ y)^d * ∏ j, S (w j) y
    rw [Finset.prod_mul_distrib,Finset.prod_const,card_univ,Fintype.card_fin]
  have change_space : productSpace (normalized S x₀) d = (productSpace S d).map T := by
    rw [productSpace,productSpace,Submodule.map_span,←Set.range_comp]
    exact congrArg (span ℝ) (congrArg Set.range (funext same))
  have inj : Function.Injective T := by
    intro f g h
    funext y
    have nz : S x₀ y ≠ 0 := by intro z; simpa [z] using signs x₀ y
    exact mul_left_cancel₀ (pow_ne_zero d nz) (congrFun h y)
  rw [←normalized_space S x₀ signs d,change_space,Matrix.rank_eq_finrank_span_row]
  exact (Submodule.equivMapOfInjective T inj (productSpace S d)).finrank_eq.symm

/-- In degree two the tuple-indexed product matrix is the ordered-pair
matrix obtained by the standard equivalence between pairs and 2-tuples. -/
theorem degree_two [Fintype Y] (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1) :
    Module.finrank ℝ (degreeSpace (points S x₀) 2) = (BilinearSignDimension.moments S).rank := by
  classical
  rw [degree_rank S x₀ signs]
  have id : raw S 2 = (BilinearSignDimension.moments S).submatrix (finTwoArrowEquiv X) (Equiv.refl Y) := by
    ext w y
    change (∏ j : Fin 2, S (w j) y) = S (w 0) y*S (w 1) y
    rw [Fin.prod_univ_two]
  rw [id,Matrix.rank_submatrix]

/-- The Hilbert function of normalized columns is independent of the
chosen anchor, including when there are repeated column profiles. -/
theorem anchor_independent [Fintype Y] (S : Matrix X Y ℝ) (x₀ x₁ : X)
    (signs : ∀ x y,(S x y)^2=1) (d : ℕ) :
    Module.finrank ℝ (degreeSpace (points S x₀) d) =
    Module.finrank ℝ (degreeSpace (points S x₁) d) := by
  rw [degree_rank S x₀ signs,degree_rank S x₁ signs]

end
end LogRank.HigherSignMoments
