import proofs.LogRank.HigherSignMoments

/-! Positive-degree products of Boolean rows recover all nonconstant
monomials up to that degree. At an empty profile the missing constant
contributes exactly one dimension. -/

namespace LogRank.BooleanRawDegree

open Matrix Finset Submodule BooleanMomentSpace HigherSignMoments

noncomputable section

variable {X Y : Type*}

def table (p : Y → Finset X) : Matrix X Y ℝ := fun x ↦ mono p {x}

theorem entry [DecidableEq X] (p : Y → Finset X) (x : X) (y : Y) :
    table p x y = if x∈p y then 1 else 0 := by
  classical
  simp [table,mono]

/-- A product with repetitions tests precisely the coordinates in the
image of its tuple of row labels. -/
theorem tuple_row [DecidableEq X] (p : Y → Finset X) (d : ℕ) (w : Fin d → X) :
    (raw (table p) d).row w = mono p (univ.image w) := by
  classical
  funext y
  change (∏ j,table p (w j) y) = _
  by_cases sub : univ.image w ⊆ p y
  · have each (j : Fin d) : w j ∈ p y := sub (mem_image_of_mem w (mem_univ j))
    simp [entry,each,mono,sub]
  · have missing : ∃ j, w j ∉ p y := by
      by_contra! h
      apply sub
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact h j
    obtain ⟨j,hj⟩ := missing
    rw [show mono p (univ.image w) y=0 by simp [mono,sub]]
    exact prod_eq_zero (mem_univ j) (by simp [entry,hj])

private theorem represents [DecidableEq X] (s : Finset X) (d : ℕ) (cap : s.card≤d) (nonempty : s.Nonempty) :
    ∃ w : Fin d → X, univ.image w=s := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  letI : Nonempty s := ⟨⟨x,hx⟩⟩
  let e : s ↪ Fin d := (Fintype.equivFin s).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Fintype.card_coe] using cap))
  let w (j : Fin d) : X := (Function.invFun e j).val
  refine ⟨w,?_⟩
  ext z
  constructor
  · rintro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact (Function.invFun e j).property
  · intro hz
    let v : s := ⟨z,hz⟩
    refine mem_image.mpr ⟨e v,mem_univ _,?_⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun e.injective v)

/-- For any profiles the filtered space is the sum of the positive
product space and the constants; the summands may overlap. -/
theorem space (p : Y → Finset X) (d : ℕ) :
    degreeSpace p d = productSpace (table p) d ⊔ span ℝ {(1:Y→ℝ)} := by
  classical
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨s,small,rfl⟩
    by_cases empty : s=∅
    · rw [empty,BooleanMomentSpace.empty]
      exact (show span ℝ {(1:Y→ℝ)} ≤ productSpace (table p) d ⊔ span ℝ {(1:Y→ℝ)} from le_sup_right)
        (subset_span (Set.mem_singleton _))
    · obtain ⟨w,labels⟩ := represents s d small (nonempty_iff_ne_empty.mpr empty)
      rw [←labels,←tuple_row]
      exact (show productSpace (table p) d ≤ productSpace (table p) d ⊔ span ℝ {(1:Y→ℝ)} from le_sup_left)
        (subset_span ⟨w,rfl⟩)
  · apply sup_le
    · apply span_le.mpr
      rintro _ ⟨w,rfl⟩
      rw [tuple_row]
      exact BooleanMomentSpace.mem _ _ _ (card_image_le.trans_eq (by simp))
    · apply (span_singleton_le_iff_mem _ _).mpr
      rw [←BooleanMomentSpace.empty p]
      exact BooleanMomentSpace.mem _ _ _ (by simp)

/-- All positive-degree products vanish at the empty profile. The
constant function is independent of their span. -/
theorem degree_rank [Fintype X] [Fintype Y] (p : Y → Finset X) (y₀ : Y) (empty : p y₀=∅)
    (d : ℕ) (positive : 0<d) : Module.finrank ℝ (degreeSpace p d) = (raw (table p) d).rank+1 := by
  classical
  let U := productSpace (table p) d
  have vanishes : U ≤ LinearMap.ker (LinearMap.proj (R:=ℝ) (φ:=fun _ : Y ↦ ℝ) y₀) := by
    apply span_le.mpr
    rintro _ ⟨w,rfl⟩
    change (∏ j : Fin d,table p (w j) y₀)=0
    exact prod_eq_zero (mem_univ (⟨0,positive⟩ : Fin d)) (by simp [entry,empty])
  have outside : (1:Y→ℝ) ∉ U := by
    intro h
    have eqn : (1:ℝ)=0 := vanishes h
    norm_num at eqn
  have nz : (1:Y→ℝ)≠0 := by intro h; have eqn := congrFun h y₀; norm_num at eqn
  have disjoint := disjoint_span_singleton.mpr (fun h ↦ (outside h).elim)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U (span ℝ {(1:Y→ℝ)})
  rw [disjoint.eq_bot,finrank_bot,Nat.add_zero,finrank_span_singleton nz] at dim
  rw [space,Matrix.rank_eq_finrank_span_row]
  exact dim

end
end LogRank.BooleanRawDegree
