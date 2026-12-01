import proofs.LogRank.HigherSignMoments

/-! A query of one Boolean coordinate cannot retain the whole degree-d
evaluation space on one side while retaining positive degree-(d−1)
information on the other. -/

namespace LogRank.MomentQueryDescent

open Finset Submodule Matrix BooleanMomentSpace HigherSignMoments NormalizedSignMoments

noncomputable section

variable {I Y L R : Type*}

/-- Restricting k-degree functions to an arbitrary indexed family
surjects onto its full k-degree evaluation space. -/
theorem map_degree (p : Y → Finset I) (f : L → Y) (k : ℕ) :
    (degreeSpace p k).map (LinearMap.funLeft ℝ ℝ f) = degreeSpace (p ∘ f) k := by
  rw [degreeSpace,Submodule.map_span,degreeSpace]
  apply congrArg (span ℝ)
  ext v
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨s,hs,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨_,⟨s,hs,rfl⟩,rfl⟩

variable [DecidableEq I]

/-- Mask a monomial so that it vanishes on the b-fiber and agrees with
the original monomial on its opposite. This costs at most one degree. -/
private def mask (p : Y → Finset I) (i : I) (b : Bool) (s : Finset I) : Y → ℝ :=
  if b then mono p s - mono p (insert i s) else mono p (insert i s)

private theorem mask_mem (p : Y → Finset I) (i : I) (b : Bool) (s : Finset I)
    (d : ℕ) (bound : s.card≤d) : mask p i b s ∈ degreeSpace p (d+1) := by
  have newMono := BooleanMomentSpace.mem p (insert i s) (d+1)
    ((card_insert_le i s).trans (Nat.succ_le_succ bound))
  cases b with
  | false => exact newMono
  | true => exact (degreeSpace p _).sub_mem (BooleanMomentSpace.mem _ _ _ (by omega)) newMono

private theorem mask_apply (p : Y → Finset I) (i : I) (b : Bool) (s : Finset I) (y : Y) :
    mask p i b s y = if decide (i∈p y)=b then 0 else mono p s y := by
  cases b <;> by_cases hb:i∈p y <;> by_cases hs:s⊆p y <;>
    simp [mask,mono,insert_subset_iff,hb,hs]

/-- The maps may repeat labels or omit points of either fiber. On one
side the full degree-(d+1) rank survives in the range of restriction;
the opposite degree-d space is an image of its kernel. -/
theorem query (p : Y → Finset I) (i : I) (b : Bool) (f : L → Y) (g : R → Y)
    [Fintype Y] [Fintype L] [Fintype R] (d : ℕ)
    (left : ∀ x, decide (i∈p (f x))=b) (right : ∀ x, decide (i∈p (g x))=!b) :
    Module.finrank ℝ (degreeSpace (p ∘ f) (d+1)) + Module.finrank ℝ (degreeSpace (p ∘ g) d)
      ≤ Module.finrank ℝ (degreeSpace p (d+1)) := by
  classical
  let U := degreeSpace p (d+1)
  let restrict := (LinearMap.funLeft ℝ ℝ f).domRestrict U
  let project := ((LinearMap.funLeft ℝ ℝ g).comp U.subtype).comp (LinearMap.ker restrict).subtype
  have image : degreeSpace (p ∘ g) d ≤ LinearMap.range project := by
    apply span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    let v : U := ⟨mask p i b s,mask_mem p i b s d hs⟩
    have ker : v ∈ LinearMap.ker restrict := by
      apply funext
      intro x
      change mask p i b s (f x) = 0
      rw [mask_apply,left,if_pos rfl]
    refine ⟨⟨v,ker⟩,?_⟩
    funext x
    change mask p i b s (g x) = mono p s (g x)
    rw [mask_apply,right]
    cases b <;> rfl
  have lower := (Submodule.finrank_mono image).trans (LinearMap.finrank_range_le project)
  have dim := restrict.finrank_range_add_finrank_ker
  rw [show LinearMap.range restrict = degreeSpace (p ∘ f) (d+1) from
    (LinearMap.range_domRestrict ..).trans (map_degree p f _)] at dim
  exact (Nat.add_le_add_left lower _).trans dim.le

/-- Boolean coordinate test on the original inputs. -/
abbrev Fiber (p : Y → Finset I) (i : I) (b : Bool) := {y : Y // decide (i∈p y)=b}

theorem fiber_query [Fintype Y] (p : Y → Finset I) (i : I) (b : Bool) (d : ℕ) :
    Module.finrank ℝ (degreeSpace (fun y : Fiber p i b ↦ p y.val) (d+1)) +
      Module.finrank ℝ (degreeSpace (fun y : Fiber p i (!b) ↦ p y.val) d) ≤
      Module.finrank ℝ (degreeSpace p (d+1)) :=
  query p i b Subtype.val Subtype.val d (fun y ↦ y.property) (fun y ↦ y.property)

variable {X : Type*}

/-- The Boolean test revealing whether the two designated sign rows
disagree at Bob's column. -/
def disagreement (S : Matrix X Y ℝ) (a i : X) (y : Y) := decide (S a y*S i y= -1)

/-- For a sign matrix a coordinate of a normalized profile is the
disagreement bit of two actual rows. Raw product ranks obey the same
descent on arbitrary restrictions to the two outcomes. -/
theorem raw_query [Fintype X] [Fintype Y] [Fintype L] [Fintype R]
    (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1)
    (a i : X) (b : Bool) (f : L → Y) (g : R → Y) (d : ℕ)
    (left : ∀ x, disagreement S a i (f x)=b) (right : ∀ x, disagreement S a i (g x)=!b) :
    (raw (S.submatrix id f) (d+1)).rank + (raw (S.submatrix id g) d).rank ≤ (raw S (d+1)).rank := by
  classical
  have tag (y : Y) : decide (i∈points S a y) = disagreement S a i y := by
    simp [points,profile,disagreement,Matrix.col_apply]
  have step := query (points S a) i b f g d (fun x ↦ (tag _).trans (left x)) (fun x ↦ (tag _).trans (right x))
  change Module.finrank ℝ (degreeSpace (points (S.submatrix id f) a) (d+1)) +
    Module.finrank ℝ (degreeSpace (points (S.submatrix id g) a) d) ≤
    Module.finrank ℝ (degreeSpace (points S a) (d+1)) at step
  rw [degree_rank (S.submatrix id f) a (fun x y ↦ signs x (f y)) (d+1),
    degree_rank (S.submatrix id g) a (fun x y ↦ signs x (g y)) d,degree_rank S a signs (d+1)] at step
  exact step

private theorem rank_pair [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (a : X) (hM : ∀ x y,(M x y)^2=1) :
    (raw M 2).rank = (BilinearSignDimension.moments M).rank :=
  (degree_rank M a hM 2).symm.trans (degree_two M a hM)

/-- In degree two the cross term is exactly the ordinary signed rank,
and the high term is the ordinary pair-product matrix on each side. -/
theorem quadratic_query [Fintype X] [Fintype Y] [Fintype L] [Fintype R]
    (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1)
    (a i : X) (b : Bool) (f : L → Y) (g : R → Y)
    (left : ∀ x, disagreement S a i (f x)=b) (right : ∀ x, disagreement S a i (g x)=!b) :
    (BilinearSignDimension.moments (S.submatrix id f)).rank + (S.submatrix id g).rank ≤
      (BilinearSignDimension.moments S).rank := by
  classical
  have one := (degree_rank (S.submatrix id g) a (fun x y ↦ signs x (g y)) 1).symm.trans
    (NormalizedSignMoments.degree_one (S.submatrix id g) a (fun x y ↦ signs x (g y)))
  have step := raw_query S signs a i b f g 1 left right
  change (raw (S.submatrix id f) 2).rank + (raw (S.submatrix id g) 1).rank ≤ (raw S 2).rank at step
  rw [rank_pair (S.submatrix id f) a (fun x y ↦ signs x (f y)),one,rank_pair S a signs] at step
  exact step

/-- The two actual fibers of the sign-row disagreement test. -/
abbrev SignFiber (S : Matrix X Y ℝ) (a i : X) (b : Bool) := {y : Y // disagreement S a i y=b}

theorem raw_fibers [Fintype X] [Fintype Y] (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1)
    (a i : X) (b : Bool) (d : ℕ) :
    (raw (S.submatrix id (Subtype.val : SignFiber S a i b → Y)) (d+1)).rank +
      (raw (S.submatrix id (Subtype.val : SignFiber S a i (!b) → Y)) d).rank ≤ (raw S (d+1)).rank :=
  raw_query S signs a i b _ _ d (fun x ↦ x.property) (fun x ↦ x.property)

end
end LogRank.MomentQueryDescent
