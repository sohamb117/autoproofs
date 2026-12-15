import proofs.LogRank.RankCutProtocol
import proofs.LogRank.IntegerRankReduction
import proofs.LogRank.LineCubeFeatures

/-! Masked lines in a finite affine plane. Two distinct lines meet in at
most one point, making the point-incidence product a binary matrix. -/

namespace LogRank.AffineLineMatrix

open Matrix

abbrev Line (F : Type*) := F × F
abbrev Point (F : Type*) := F × F

variable {F : Type*} [Field F]

def point (l : Line F) (x : F) : Point F := (x,l.1*x+l.2)

def embedding (l : Line F) : F ↪ Point F :=
  ⟨point l,fun _ _ e ↦ congrArg Prod.fst e⟩

variable [Fintype F] [DecidableEq F]

def support (l : Line F) : Finset (Point F) := Finset.univ.map (embedding l)

omit [DecidableEq F] in
@[simp] theorem support_card (l : Line F) : (support l).card = Fintype.card F := by
  simp [support]

omit [DecidableEq F] in
@[simp] theorem mem_support (l : Line F) (z : Point F) : z∈support l ↔ z.2=l.1*z.1+l.2 := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h
    rfl
  · intro h
    exact Finset.mem_map.mpr ⟨z.1,Finset.mem_univ _,Prod.ext rfl h.symm⟩

/-- Two distinct graphs of affine functions share at most one point. -/
theorem inter_card_le_one (l t : Line F) (diff : l≠t) : (support l ∩ support t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xl,xt⟩ := Finset.mem_inter.mp hx
  obtain ⟨yl,yt⟩ := Finset.mem_inter.mp hy
  rw [mem_support] at xl xt yl yt
  have hx' := xl.symm.trans xt
  have hy' := yl.symm.trans yt
  have slopes : l.1≠t.1 := by
    intro e
    apply diff
    exact Prod.ext e (by rw [←e] at hx'; exact add_left_cancel hx')
  have zero : (l.1-t.1)*(x.1-y.1)=0 := by linear_combination hx' - hy'
  have eqx : x.1=y.1 := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr slopes))
  exact Prod.ext eqx (by rw [xl,yl,eqx])

/-- All intercepts for each slope in D. -/
def bySlopes (D : Finset F) : Finset (Line F) := D ×ˢ Finset.univ

omit [Field F] [DecidableEq F] in
@[simp] theorem mem_bySlopes (D : Finset F) (l : Line F) : l∈bySlopes D ↔ l.1∈D := by
  simp [bySlopes]

omit [Field F] [DecidableEq F] in
@[simp] theorem bySlopes_card (D : Finset F) : (bySlopes D).card=D.card*Fintype.card F := by
  simp [bySlopes]

omit [Field F] [DecidableEq F] in
theorem bySlopes_disjoint {D E : Finset F} (disj : Disjoint D E) : Disjoint (bySlopes D) (bySlopes E) :=
  Finset.disjoint_left.mpr (fun _ h e ↦ Finset.disjoint_left.mp disj ((mem_bySlopes ..).mp h) ((mem_bySlopes ..).mp e))

omit [DecidableEq F] in
theorem bySlopes_covers {D : Finset F} (nonempty : D.Nonempty) (x : Point F) :
    ∃ l∈bySlopes D,x∈support l := by
  obtain ⟨s,hs⟩ := nonempty
  exact ⟨(s,x.2-s*x.1),(mem_bySlopes ..).mpr hs,(mem_support ..).mpr (by dsimp; ring)⟩

abbrev Word (F : Type*) (A : Finset (Line F)) := A × (F → Bool)

def slots (A : Finset (Line F)) (l : A) : F ↪ Point F := embedding l.val

abbrev selected (A : Finset (Line F)) (x : Word F A) : Finset (Point F) :=
  LineCubeSpan.points (slots A) x

abbrev feature (K : Type*) [Zero K] [One K] (A : Finset (Line F)) :
    Matrix (Word F A) (Point F) K := LineCubeSpan.cube K (slots A)

/-- The number of common selected points. For disjoint line families it
is zero or one. -/
def matrix (A B : Finset (Line F)) : Matrix (Word F A) (Word F B) ℤ :=
  fun x y ↦ ((selected A x ∩ selected B y).card : ℤ)

omit [DecidableEq F] in
theorem selected_subset (A : Finset (Line F)) (x : Word F A) : selected A x ⊆ support x.1.val := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hv
  exact Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩

/-- Distinct affine lines make the masked communication matrix binary. -/
theorem binary (A B : Finset (Line F)) (disj : Disjoint A B) (x : Word F A) (y : Word F B) :
    matrix A B x y=0 ∨ matrix A B x y=1 := by
  have diff : x.1.val≠y.1.val := fun e ↦ Finset.disjoint_left.mp disj (e ▸ x.1.property) y.1.property
  have cap := (Finset.card_le_card (Finset.inter_subset_inter (selected_subset A x) (selected_subset B y))).trans
    (inter_card_le_one _ _ diff)
  change ((selected A x ∩ selected B y).card : ℤ)=0 ∨ ((selected A x ∩ selected B y).card : ℤ)=1
  omega

/-- Reduction of entries to any field factors through the point coordinates. -/
theorem cast_eq (K : Type*) [Field K] (A B : Finset (Line F)) :
    (matrix A B).map (Int.castRingHom K) = feature K A * (feature K B).transpose := by
  classical
  ext x y
  let C := selected A x ∩ selected B y
  have sum : (∑ z : Point F, (feature K A x z)*(feature K B y z)) =
      ∑ z : Point F, if z∈C then (1:K) else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    change (if z∈selected A x then (1:K) else 0)*(if z∈selected B y then 1 else 0) = _
    by_cases hx : z∈selected A x <;> by_cases hy : z∈selected B y <;>
      simp [hx,hy,C]
  have count : (∑ z : Point F, if z∈C then (1:K) else 0) = C.card := by simp
  change (((C.card : ℕ) : ℤ) : K) = ∑ z : Point F,(feature K A x z)*(feature K B y z)
  simpa only [Int.cast_natCast] using (sum.trans count).symm

/-- The two rectangular factors for a restricted communication matrix
retain all point coordinates. -/
theorem section_eq (K : Type*) [Field K] (A B : Finset (Line F))
    (P : Finset (Word F A)) (Q : Finset (Word F B)) :
    RankCutProtocol.sectionMatrix ((matrix A B).map (Int.castRingHom K)) P Q =
      (feature K A).submatrix (Subtype.val : P→Word F A) id *
        ((feature K B).submatrix (Subtype.val : Q→Word F B) id).transpose := by
  rw [cast_eq]
  exact Matrix.submatrix_mul _ _ _ id _ Function.bijective_id

/-- A single selected point occurs as an input whenever the family
contains a line through that point. -/
theorem singleton_word (A : Finset (Line F)) (z : Point F) (cover : ∃ l∈A,z∈support l) :
    ∃ x : Word F A,selected A x={z} := by
  classical
  obtain ⟨l,hl,mem⟩ := cover
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp mem
  refine ⟨(⟨l,hl⟩,fun v ↦ decide (v=u)),?_⟩
  ext v
  simp [selected,LineCubeSpan.points,slots,embedding,eq_comm]

/-- Any two covering families have point-dimensional rank in every
field: singleton masks give an identity minor of that size. -/
theorem rank_eq (K : Type*) [Field K] (A B : Finset (Line F))
    (ca : ∀ z,∃ l∈A,z∈support l) (cb : ∀ z,∃ l∈B,z∈support l) :
    ((matrix A B).map (Int.castRingHom K)).rank = (Fintype.card F)^2 := by
  classical
  choose x hx using fun z ↦ singleton_word A z (ca z)
  choose y hy using fun z ↦ singleton_word B z (cb z)
  have eye : ((matrix A B).map (Int.castRingHom K)).submatrix x y = 1 := by
    ext v w
    change ((((selected A (x v) ∩ selected B (y w)).card : ℕ) : ℤ) : K)=_
    by_cases h : v=w <;> simp [hx,hy,h,Matrix.one_apply]
  have lower := IntegerRankReduction.submatrix_le ((matrix A B).map (Int.castRingHom K)) x y
  rw [eye,Matrix.rank_one,Fintype.card_prod,←pow_two] at lower
  apply le_antisymm _ lower
  rw [cast_eq]
  simpa only [Fintype.card_prod,pow_two] using
    (Matrix.rank_mul_le_left (feature K A) (feature K B).transpose).trans (Matrix.rank_le_card_width _)

/-- A nonempty collection of slopes, with all intercepts, gives full
point rank on both sides. -/
theorem rank_bySlopes (K : Type*) [Field K] (D E : Finset F) (hd : D.Nonempty) (he : E.Nonempty) :
    ((matrix (bySlopes D) (bySlopes E)).map (Int.castRingHom K)).rank = (Fintype.card F)^2 :=
  rank_eq K _ _ (bySlopes_covers hd) (bySlopes_covers he)

end LogRank.AffineLineMatrix
