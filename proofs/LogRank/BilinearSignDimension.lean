import proofs.LogRank.QuadraticColumnProtocol
import proofs.LogRank.QuadraticProductDimension

/-! The rank of products of pairs of rows is bounded by the sign rank
plus the deficit in the rank of products of pairs of basis columns. -/

namespace LogRank.BilinearSignDimension

open Finset Matrix Submodule QuadraticCoefficientSpace

noncomputable section

variable {X Y I : Type*} [Fintype I] [DecidableEq I]

/-- All ordered pairwise products of rows. -/
def moments (S : Matrix X Y ℝ) : Matrix (X×X) Y ℝ := fun p y ↦ S p.1 y*S p.2 y

def diagonal (C : I→X→ℝ) : (I→ℝ) →ₗ[ℝ] ((X×X)→ℝ) where
  toFun a p := ∑ i,a i*(C i p.1*C i p.2)
  map_add' a b := by ext p; simp [add_mul,sum_add_distrib]
  map_smul' a b := by ext p; simp [mul_assoc,mul_sum]

def tensor (C : I→X→ℝ) : Matrix I I ℝ →ₗ[ℝ] ((X×X)→ℝ) where
  toFun z p := ∑ i,∑ j,z i j*(C i p.1*C j p.2)
  map_add' a b := by ext p; simp [Matrix.add_apply,add_mul,sum_add_distrib]
  map_smul' a b := by ext p; simp [Matrix.smul_apply,mul_assoc,mul_sum]

/-- Bilinear expansion for two possibly different row indices. -/
theorem expand (C : I→X→ℝ) (a : I→ℝ) (x x' : X) :
    eval C a x * eval C a x' = diagonal C (fun i ↦ (a i)^2) (x,x')+tensor C (off a) (x,x') := by
  have part (i j : I) :
      (a i*C i x)*(a j*C j x')=(if j=i then (a i)^2*(C i x*C i x') else 0)+off a i j*(C i x*C j x') := by
    by_cases e:i=j
    · subst j
      simp [off]
      ring
    · simp [off,e,Ne.symm e]
      ring
  change (∑ i,a i*C i x)*(∑ j,a j*C j x')= _
  rw [sum_mul_sum]
  simp_rw [part,sum_add_distrib]
  simp [diagonal,tensor,sum_add_distrib]

/-- The moment columns are diagonal tensors plus images of constant-evaluation
relations. The diagonal tensors need at most one dimension per generator. -/
theorem rank_le [Fintype X] [Fintype Y] (S : Matrix X Y ℝ) (C : I→X→ℝ)
    (signs : ∀ x y,(S x y)^2=1) (base : ∀ i x,(C i x)^2=1)
    (spans : ∀ y,S.col y∈LinearMap.range (eval C)) :
    (moments S).rank≤Fintype.card I+Module.finrank ℝ (relations C) := by
  let V := LinearMap.range (diagonal C)
  let W := (relations C).map (tensor C)
  have cover : Submodule.span ℝ (Set.range (moments S).col) ≤ V⊔W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨a,ha⟩ := spans y
    have rel := off_mem C a base (fun x ↦ by rw [ha]; exact signs x y)
    have rep : (moments S).col y=diagonal C (fun i ↦ (a i)^2)+tensor C (off a) := by
      funext p
      obtain ⟨x,x'⟩ := p
      exact (congrArg₂ (·*·) (congrFun ha x).symm (congrFun ha x').symm).trans (expand C a x x')
    rw [rep]
    exact Submodule.add_mem_sup ⟨_,rfl⟩ ⟨_,rel,rfl⟩
  have dv : Module.finrank ℝ V ≤ Fintype.card I :=
    (LinearMap.finrank_range_le (diagonal C)).trans_eq (Module.finrank_pi ℝ)
  have dw : Module.finrank ℝ W ≤ Module.finrank ℝ (relations C) := Submodule.finrank_map_le _ _
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono cover).trans ((Submodule.finrank_add_le_finrank_add_finrank V W).trans (Nat.add_le_add dv dw))

/-- All terms in the bound are ordinary matrix ranks. -/
theorem rank_sum [Fintype X] [Fintype Y] [Nonempty X] (S : Matrix X Y ℝ)
    (signs : ∀ x y,(S x y)^2=1) : ∃ f : Fin S.rank → Y,
    (moments S).rank+(QuadraticProductDimension.table (fun i ↦ S.col (f i))).rank≤
      S.rank + 1 + S.rank.choose 2 := by
  obtain ⟨f,hf⟩ := QuadraticColumnProtocol.basis S
  refine ⟨f,?_⟩
  let C (i : Fin S.rank) := S.col (f i)
  have le := rank_le S C signs (fun i x ↦ signs x (f i)) hf
  have de := QuadraticProductDimension.dimension_add C
  rw [←QuadraticProductDimension.table_rank, Fintype.card_fin] at de
  rw [Fintype.card_fin] at le
  change (moments S).rank+(QuadraticProductDimension.table C).rank≤_
  omega

end
end LogRank.BilinearSignDimension
