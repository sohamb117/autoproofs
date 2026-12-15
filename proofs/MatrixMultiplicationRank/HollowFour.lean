import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace HollowFour
open Matrix Module
variable {F : Type*} [Field F]
abbrev I := Fin 4
abbrev E := Fin 6

def wedge (l r : E → I) (a : I → F) : Matrix E I F := fun e k =>
  (if k=r e then a (l e) else 0) - (if k=l e then a (r e) else 0)

theorem wedge_kernel (l r : E → I) (a : I → F) : (wedge l r a).mulVec a = 0 := by
  funext e
  simp [Matrix.mulVec, dotProduct, wedge, sub_mul, Finset.sum_sub_distrib, ite_mul]
  ring

theorem wedge_rank (l r : E → I) (a : I → F) : (wedge l r a).rank ≤ 3 := by
  by_cases h : a=0
  · subst a
    have zero : wedge (F:=F) l r 0 = 0 := by ext; simp [wedge]
    simp [zero]
  let f := (wedge l r a).mulVecLin
  have ha : a ∈ LinearMap.ker f := wedge_kernel l r a
  have positive : 0 < finrank F (LinearMap.ker f) := by
    apply Module.finrank_pos_iff.mpr
    exact ⟨⟨⟨a,ha⟩,0,fun eq => h (congrArg Subtype.val eq)⟩⟩
  have dimension := f.finrank_range_add_finrank_ker
  have domain : finrank F (I → F)=4 := by simp [I]
  rw [domain] at dimension
  change finrank F (LinearMap.range f) ≤ 3
  omega

def extend (b : I → F) : Matrix (E × I) E F := fun x e => if e=x.1 then b x.2 else 0
def collapse (c : I → F) : Matrix I (I × I) F := fun k y => if k=y.1 then c y.2 else 0

def simple (l r : E → I) (a b c : I → F) : Matrix (E × I) (I × I) F :=
  fun x y => wedge l r a x.1 y.1 * b x.2 * c y.2

theorem simple_factor (l r : E → I) (a b c : I → F) :
    simple l r a b c = extend b * wedge l r a * collapse c := by
  ext x y
  simp [simple, Matrix.mul_apply, extend, collapse, ite_mul, mul_ite, mul_comm]

theorem simple_rank (l r : E → I) (a b c : I → F) : (simple l r a b c).rank ≤ 3 := by
  rw [simple_factor]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (wedge_rank l r a))

theorem rank_add (a b : Matrix (E × I) (I × I) F) : (a+b).rank ≤ a.rank + b.rank := by
  change finrank F (LinearMap.range (a+b).mulVecLin) ≤ finrank F (LinearMap.range a.mulVecLin) + finrank F (LinearMap.range b.mulVecLin)
  rw [Matrix.mulVecLin_add]
  have le : LinearMap.range (a.mulVecLin+b.mulVecLin) ≤ LinearMap.range a.mulVecLin ⊔ LinearMap.range b.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range a.mulVecLin) (LinearMap.range b.mulVecLin)
  exact (Submodule.finrank_mono le).trans (by omega)

theorem four (l r : E → I) (a b c : Fin 4 → I → F) :
    (∑ t, simple l r (a t) (b t) (c t)).rank ≤ 12 := by
  let m := fun t : Fin 4 => simple l r (a t) (b t) (c t)
  change (∑ t, m t).rank ≤ 12
  rw [Fin.sum_univ_four]
  have h0 := simple_rank l r (a 0) (b 0) (c 0)
  have h1 := simple_rank l r (a 1) (b 1) (c 1)
  have h2 := simple_rank l r (a 2) (b 2) (c 2)
  have h3 := simple_rank l r (a 3) (b 3) (c 3)
  have p := rank_add (m 0) (m 1)
  have q := rank_add (m 0 + m 1) (m 2)
  have t := rank_add (m 0 + m 1 + m 2) (m 3)
  dsimp [m] at *
  omega


def flatten (l r : E → I) (t : I → I → I → F) : Matrix (E × I) (I × I) F :=
  fun x y => (if y.1=r x.1 then t (l x.1) x.2 y.2 else 0) -
    (if y.1=l x.1 then t (r x.1) x.2 y.2 else 0)

/-- The first Koszul matrix of any sum of four simple tensors has rank at most twelve. -/
theorem flatten_four (l r : E → I) (a b c : Fin 4 → I → F) :
    (flatten l r (fun i j k => ∑ t, a t i*b t j*c t k)).rank ≤ 12 := by
  have eq : flatten l r (fun i j k => ∑ t, a t i*b t j*c t k) =
      ∑ t, simple l r (a t) (b t) (c t) := by
    ext x y
    by_cases h : y.1=r x.1 <;> by_cases g : y.1=l x.1 <;>
      simp [flatten, simple, wedge, h, g, Matrix.sum_apply, sub_mul, Finset.sum_sub_distrib]
  rw [eq]
  exact four l r a b c

/-- With a normalized primitive pivot, a test whose evaluation is divisible by t
can be corrected into the exact rational annihilator without changing it modulo t. -/
theorem lift_annihilator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] R) (pivot v : M) (t z : R) (unit : f pivot=1) (multiple : f v=t*z) :
    ∃ v' w : M, f v'=0 ∧ v'=v+t•w := by
  refine ⟨v-(t*z)•pivot,-(z•pivot),?_,?_⟩
  · simp [unit,multiple]
  · simp [sub_eq_add_neg,smul_smul]

#print axioms lift_annihilator
#print axioms flatten_four
end HollowFour
