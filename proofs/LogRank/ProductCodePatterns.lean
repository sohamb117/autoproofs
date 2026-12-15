import proofs.LogRank.HigherSignMoments
import proofs.LogRank.CubeSliceCount

/-! A simultaneous pattern of j sign comparisons is the support of a
degree-j product of real row contrasts. -/

namespace LogRank.ProductCodePatterns

open Matrix Finset Submodule HigherSignMoments

noncomputable section
variable {X Y : Type*} [Fintype Y]

/-- Minimum number of nonzero evaluations of a nonzero vector in the
degree-j row-product span is strictly greater than m. -/
def Distance (S : Matrix X Y ℝ) (j m : ℕ) :=
  ∀ v ∈ productSpace S j,v ≠ 0 → m < (CubeSliceCount.support v).card

/-- A support statistic exceeding m on nonzero product-code vectors
also exceeds m on every realized pattern of pair comparisons. -/
theorem measured_pattern (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (j m : ℕ)
    (measure : Finset Y → ℕ)
    (dist : ∀ v ∈ productSpace S j,v ≠ 0 → m < measure (CubeSliceCount.support v))
    (a b : Fin j → X) (tag : Fin j → Bool) (w : Y)
    (observed : ∀ i, decide (S (a i) w = S (b i) w) = tag i) :
    m < measure (univ.filter (fun y ↦ ∀ i,decide (S (a i) y=S (b i) y)=tag i)) := by
  classical
  let C : Matrix (Fin j) Y ℝ := fun i y ↦ if tag i then S (a i) y+S (b i) y else S (a i) y-S (b i) y
  have spans : span ℝ (Set.range C.row) ≤ span ℝ (Set.range S.row) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have ha : S.row (a i) ∈ span ℝ (Set.range S.row) := subset_span ⟨_,rfl⟩
    have hb : S.row (b i) ∈ span ℝ (Set.range S.row) := subset_span ⟨_,rfl⟩
    cases t : tag i
    · exact (show C.row i = S.row (a i)-S.row (b i) by ext y; simp [C,Matrix.row,t]) ▸
        Submodule.sub_mem _ ha hb
    · exact (show C.row i = S.row (a i)+S.row (b i) by ext y; simp [C,Matrix.row,t]) ▸
        Submodule.add_mem _ ha hb
  let v := (raw C j).row id
  have inside : v ∈ productSpace S j := productSpace_mono C S spans j (subset_span ⟨id,rfl⟩)
  have iff_val (y : Y) : v y ≠ 0 ↔ ∀ i,decide (S (a i) y=S (b i) y)=tag i := by
    change ((∏ i, C i y) ≠ 0) ↔ _
    rw [Finset.prod_ne_zero_iff]
    simp only [mem_univ,true_implies]
    apply forall_congr'
    intro i
    rcases sq_eq_one_iff.mp (sg (a i) y) with ha|ha <;>
      rcases sq_eq_one_iff.mp (sg (b i) y) with hb|hb <;>
      cases h : tag i <;> norm_num [C,h,ha,hb]
  have nonzero : v ≠ 0 := fun eqn ↦ (iff_val w).mpr observed (congrFun eqn w)
  have equal : CubeSliceCount.support v =
      univ.filter (fun y ↦ ∀ i,decide (S (a i) y=S (b i) y)=tag i) := by
    ext y
    simpa only [CubeSliceCount.support,mem_filter,mem_univ,true_and] using iff_val y
  exact equal ▸ dist v inside nonzero

/-- Every realized simultaneous agreement/disagreement pattern for j
public pairs of rows occurs on more than m column labels. -/
theorem pattern (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (j m : ℕ)
    (dist : Distance S j m) (a b : Fin j → X) (tag : Fin j → Bool) (w : Y)
    (observed : ∀ i, decide (S (a i) w = S (b i) w) = tag i) :
    m < (univ.filter (fun y ↦ ∀ i,decide (S (a i) y=S (b i) y)=tag i)).card :=
  measured_pattern S sg j m Finset.card dist a b tag w observed

end
end LogRank.ProductCodePatterns
