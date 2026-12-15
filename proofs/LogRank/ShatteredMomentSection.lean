import proofs.LogRank.MomentShattering
import proofs.LogRank.CubicSaturationExample
import proofs.LogRank.HigherSignMoments

/-! Restricting a sign matrix to the anchor and a shattered set of rows
gives a full cube of normalized column profiles. The ordinary rank and
the rank of the ordered row products can both be computed exactly. -/

namespace LogRank.ShatteredMomentSection

open Finset Matrix StandardMonomialBasis BooleanMomentSpace NormalizedSignMoments

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

abbrev Rows (x₀ : X) (T : Finset X) := ↥(insert x₀ T)

def rowSection (S : Matrix X Y ℝ) (x₀ : X) (T : Finset X) : Matrix (Rows x₀ T) Y ℝ :=
  S.submatrix Subtype.val id

def anchor (x₀ : X) (T : Finset X) : Rows x₀ T := ⟨x₀,mem_insert_self _ _⟩

def coordinates (x₀ : X) (T : Finset X) : Finset (Rows x₀ T) := univ.erase (anchor x₀ T)

omit [Fintype Y] [DecidableEq X] in
private theorem anchor_missing (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1) (y : Y) :
    x₀ ∉ points S x₀ y := by
  simp only [points,profile,mem_filter,mem_univ,true_and,Matrix.col_apply,←pow_two,signs]
  norm_num

/-- The normalized anchor bit is zero in every column and cannot occur
in a selected support. -/
theorem outside (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (T : Finset X) (selected : T∈family (points S x₀)) : x₀∉T := by
  intro hx
  obtain ⟨y,pat⟩ := MomentShattering.witness (points S x₀) T selected T (Subset.refl T)
  exact anchor_missing S x₀ signs y ((mem_inter.mp (pat.symm ▸ hx)).1)

omit [Fintype Y] in
private theorem maps_to_original (S : Matrix X Y ℝ) (x₀ : X) (T : Finset X) (y : Y) (i : Rows x₀ T) :
    i ∈ points (rowSection S x₀ T) (anchor x₀ T) y ↔ i.val ∈ points S x₀ y := by
  simp only [points,profile,mem_filter,mem_univ,true_and]
  rfl

omit [Fintype X] in
private theorem coords_card (x₀ : X) (T : Finset X) (missing : x₀∉T) :
    (coordinates x₀ T).card = T.card := by
  rw [coordinates,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe,card_insert_of_not_mem missing]
  omega

/-- On the actual row section, the normalized columns realize every
subset of the nonanchor rows. No coefficient or rank bound is assumed. -/
theorem full_cube (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (T : Finset X) (selected : T∈family (points S x₀)) :
    univ.image (points (rowSection S x₀ T) (anchor x₀ T)) = (coordinates x₀ T).powerset := by
  classical
  have inT {i : Rows x₀ T} (ne : i ≠ anchor x₀ T) : i.val∈T :=
    (mem_insert.mp i.property).resolve_left (fun h ↦ ne (Subtype.ext h))
  ext u
  constructor
  · rintro hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    apply mem_powerset.mpr
    intro i hi
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    rintro rfl
    exact anchor_missing S x₀ signs y ((maps_to_original S x₀ T y _).mp hi)
  · intro hu
    have sub := mem_powerset.mp hu
    let B := u.image Subtype.val
    have BT : B⊆T := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact inT (mem_erase.mp (sub hi)).1
    obtain ⟨y,hy⟩ := MomentShattering.witness (points S x₀) T selected B BT
    apply mem_image.mpr
    refine ⟨y,mem_univ _,?_⟩
    ext i
    rw [maps_to_original]
    by_cases eqn : i=anchor x₀ T
    · subst i
      exact iff_of_false (anchor_missing S x₀ signs y) (fun h ↦ (mem_erase.mp (sub h)).1 rfl)
    · have eqv : i.val∈points S x₀ y ↔ i.val∈B := by
        rw [←hy,mem_inter]
        simp [inT eqn]
      apply eqv.trans
      constructor
      · intro hb
        obtain ⟨j,hj,same⟩ := mem_image.mp hb
        exact (Subtype.ext same : j=i) ▸ hj
      · exact mem_image_of_mem _

/-- Select actual, distinct original column labels for all Boolean
assignments on the support. The formula is read within the row section. -/
theorem representatives (S : Matrix X Y ℝ) (x₀ : X) (T : Finset X)
    (selected : T∈family (points S x₀)) :
    ∃ f : (T → Bool) ↪ Y, ∀ a (i : T), (⟨i.val,mem_insert_of_mem i.property⟩ : Rows x₀ T) ∈
      points (rowSection S x₀ T) (anchor x₀ T) (f a) ↔ a i=true := by
  obtain ⟨f,hf⟩ := MomentShattering.cube (points S x₀) T selected
  exact ⟨f,fun a i ↦ (maps_to_original S x₀ T (f a) _).trans (hf a i)⟩

theorem degree_dimension (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (T : Finset X) (selected : T∈family (points S x₀)) (d : ℕ) :
    Module.finrank ℝ (degreeSpace (points (rowSection S x₀ T) (anchor x₀ T)) d) =
      BasisErrorPatterns.volume T.card d := by
  let p := points (rowSection S x₀ T) (anchor x₀ T)
  let U := coordinates x₀ T
  have all := full_cube S x₀ signs T selected
  have keep : family p = U.powerset := by
    apply Eq.trans (CubicSaturationExample.family_of_downset p ?_) all
    change ∀ a∈univ.image (points (rowSection S x₀ T) (anchor x₀ T)), _
    rw [all]
    intro a ha b sub
    exact mem_powerset.mpr (sub.trans (mem_powerset.mp ha))
  rw [←degree_count p d,keep]
  change (CubicSaturationExample.truncated U d).card = _
  rw [CubicSaturationExample.truncated_card,show U.card=T.card from coords_card x₀ T (outside S x₀ signs T selected)]

/-- The sparse row restriction has exactly k+1 independent rows and
1+k+choose(k,2) independent ordered row products. -/
theorem ranks (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (T : Finset X) (selected : T∈family (points S x₀)) :
    (rowSection S x₀ T).rank = 1+T.card ∧
      (BilinearSignDimension.moments (rowSection S x₀ T)).rank = 1+T.card+T.card.choose 2 := by
  let A := rowSection S x₀ T
  have squares (i : Rows x₀ T) (y : Y) : (A i y)^2=1 := signs i.val y
  rw [←degree_one A (anchor x₀ T) squares, ←HigherSignMoments.degree_two A (anchor x₀ T) squares,
    degree_dimension S x₀ signs T selected 1, degree_dimension S x₀ signs T selected 2]
  simp [BasisErrorPatterns.volume,sum_range_succ]

end
end LogRank.ShatteredMomentSection
