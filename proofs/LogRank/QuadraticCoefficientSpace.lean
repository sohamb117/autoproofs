import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The quadratic constraints satisfied by all sign columns in a fixed
linear space. A nonzero coefficient determines a coordinate projection
of the space of constant off-diagonal quadratic evaluations. -/

namespace LogRank.QuadraticCoefficientSpace

open Finset Matrix Submodule

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I]

/-- Linear combination of the original sign columns. -/
def eval (C : I→X→ℝ) : (I→ℝ) →ₗ[ℝ] (X→ℝ) where
  toFun a x := ∑ i,a i*C i x
  map_add' a b := by ext x; simp [add_mul,sum_add_distrib]
  map_smul' t a := by ext x; simp [mul_assoc,mul_sum]

/-- Quadratic evaluation of an ordered coefficient matrix. Symmetric
zero-diagonal matrices encode one free coefficient per unordered pair. -/
def quadratic (C : I→X→ℝ) : Matrix I I ℝ →ₗ[ℝ] (X→ℝ) where
  toFun z x := ∑ i,∑ j,z i j*(C i x*C j x)
  map_add' a b := by ext x; simp [Matrix.add_apply,add_mul,sum_add_distrib]
  map_smul' t a := by ext x; simp [Matrix.smul_apply,mul_assoc,mul_sum]

/-- The off-diagonal coefficients a_i a_j. -/
def off (a : I→ℝ) : Matrix I I ℝ := fun i j ↦ if i=j then 0 else a i*a j

/-- Constant evaluations include the zero relation. The coefficient
symmetry and zero diagonal exclude redundant ordered-pair variables. -/
def relations (C : I→X→ℝ) : Submodule ℝ (Matrix I I ℝ) where
  carrier := {z | (∀ i,z i i=0) ∧ (∀ i j,z i j=z j i) ∧ ∀ x y,quadratic C z x=quadratic C z y}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨da,sa,va⟩ ⟨db,sb,vb⟩
    refine ⟨fun i ↦ by simp [Matrix.add_apply,da,db],fun i j ↦ ?_,fun x y ↦ ?_⟩
    · change a i j+b i j=a j i+b j i
      rw [sa i j,sb i j]
    · rw [map_add]
      exact congrArg₂ (·+·) (va x y) (vb x y)
  smul_mem' := by
    rintro t a ⟨da,sa,va⟩
    refine ⟨fun i ↦ by simp [Matrix.smul_apply,da],fun i j ↦ ?_,fun x y ↦ ?_⟩
    · change t*a i j=t*a j i
      rw [sa i j]
    · rw [map_smul]
      exact congrArg (t*·) (va x y)

/-- Expanding a squared linear combination separates out the constant
diagonal term when the basis entries square to one. -/
theorem square_identity (C : I→X→ℝ) (a : I→ℝ) (basisSigns : ∀ i x,(C i x)^2=1) (x : X) :
    (eval C a x)^2=(∑ i,(a i)^2)+quadratic C (off a) x := by
  have part (i j : I) :
      (a i*C i x)*(a j*C j x)=(if j=i then (a i)^2 else 0)+off a i j*(C i x*C j x) := by
    by_cases e:i=j
    · subst j
      calc
        _ = (a i)^2*(C i x)^2 := by ring
        _ = _ := by simp [off,basisSigns]
    · simp [off,e,Ne.symm e]
      ring
  change (∑ i,a i*C i x)^2=(∑ i,(a i)^2)+∑ i,∑ j,off a i j*(C i x*C j x)
  rw [pow_two,sum_mul_sum]
  simp_rw [part,sum_add_distrib]
  simp

theorem off_mem (C : I→X→ℝ) (a : I→ℝ) (basisSigns : ∀ i x,(C i x)^2=1)
    (targetSigns : ∀ x,(eval C a x)^2=1) : off a∈relations C := by
  refine ⟨fun i ↦ by simp [off],fun i j ↦ ?_,fun x y ↦ ?_⟩
  · by_cases h:i=j <;> simp [off,h,eq_comm,mul_comm]
  · have vx := square_identity C a basisSigns x
    have vy := square_identity C a basisSigns y
    rw [targetSigns] at vx vy
    linarith

/-- Projection to the coefficients of pairs incident to i. -/
def incident (i : I) : Matrix I I ℝ →ₗ[ℝ] (I→ℝ) where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def localRelations (C : I→X→ℝ) (i : I) := (relations C).map (incident i)

def axis (i : I) : I→ℝ := Pi.single i 1

def pivotSpace (C : I→X→ℝ) (i : I) : Submodule ℝ (I→ℝ) :=
  span ℝ {(axis i)} ⊔ localRelations C i

/-- Dividing the i-th incident vector by a_i recovers all coefficients
except a_i itself. This confines a to a fixed linear subspace. -/
theorem coefficient_mem (C : I→X→ℝ) (a : I→ℝ) (basisSigns : ∀ i x,(C i x)^2=1)
    (targetSigns : ∀ x,(eval C a x)^2=1) (i : I) (ha : a i≠0) : a∈pivotSpace C i := by
  have z := off_mem C a basisSigns targetSigns
  have hi : incident i (off a) ∈ localRelations C i := ⟨_,z,rfl⟩
  have rep : a=a i • axis i+(a i)⁻¹ • incident i (off a) := by
    funext j
    by_cases e:i=j
    · subst j
      simp [incident,off,axis]
    · simp [incident,off,axis,e,Ne.symm e,Pi.single_apply,←mul_assoc,ha]
  rw [rep]
  apply Submodule.add_mem_sup
  · exact (span ℝ {(axis i)}).smul_mem _ (subset_span (Set.mem_singleton _))
  · exact (localRelations C i).smul_mem _ hi

theorem finrank_pivot_le (C : I→X→ℝ) (i : I) :
    Module.finrank ℝ (pivotSpace C i)≤1+Module.finrank ℝ (localRelations C i) := by
  have line : Module.finrank ℝ (span ℝ {(axis i)})≤1 := by
    have ne : axis i≠0 := fun h ↦ by have h' := congrFun h i; simp [axis] at h'
    exact (finrank_span_singleton ne).le
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_right line _)

omit [DecidableEq I] in
theorem finrank_local_le (C : I→X→ℝ) (i : I) :
    Module.finrank ℝ (localRelations C i)≤Module.finrank ℝ (relations C) :=
  Submodule.finrank_map_le _ _

end
end LogRank.QuadraticCoefficientSpace
