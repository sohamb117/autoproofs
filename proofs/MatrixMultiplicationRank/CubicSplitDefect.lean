import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A rank-one physical factor in the span of the local cubic coefficients
gives a codimension-two obstruction to fixed points of the split cubic block. -/
namespace CubicSplitDefect

abbrev F := ZMod 2
abbrev V := Fin 3 → F
abbrev P := Fin 3 → V

def leading (v : P) : V := if v 0 = 0 then (if v 1 = 0 then v 2 else v 1) else v 0

def conv (s : V) (v : P) : P := ![
  s 0 • v 0,
  s 0 • v 1 + s 1 • v 0,
  s 0 • v 2 + s 1 • v 1 + s 2 • v 0]

def axis (η : V) : V →ₗ[F] P where
  toFun u := fun j => η j • u
  map_add' a b := by ext i j; simp [mul_add]
  map_smul' a b := by ext i j; simp [mul_left_comm]

/-- A nonzero scalar multiple modulo t³ of a vector polynomial has the
same leading vector over the binary field, regardless of its leading degree. -/
theorem leading_multiple (s : V) (v : P) :
    leading (conv s v) = 0 ∨ leading (conv s v) = leading v := by
  obtain ⟨s₀,s₁,s₂,rfl⟩ : ∃ x y z : F, s = ![x,y,z] :=
    ⟨s 0,s 1,s 2, by ext i; fin_cases i <;> rfl⟩
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;>
    by_cases h₀ : v 0 = 0 <;> by_cases h₁ : v 1 = 0 <;>
    simp [conv,leading,h₀,h₁]

theorem leading_axis (η : V) (hη : η ≠ 0) (u : V) : leading (axis η u) = u := by
  obtain ⟨e₀,e₁,e₂,rfl⟩ : ∃ x y z : F, η = ![x,y,z] :=
    ⟨η 0,η 1,η 2, by ext i; fin_cases i <;> rfl⟩
  fin_cases e₀ <;> fin_cases e₁ <;> fin_cases e₂ <;>
    by_cases hu : u = 0 <;> simp_all [axis,leading]

set_option maxHeartbeats 2000000 in
/-- Suppose multiplication by a nine-dimensional split block on the three
vectors η⊗u produces scalar polynomial multiples of one local vector polynomial.
Its fixed space then has dimension at most seven. -/
theorem fixed_dim {η : V} (hη : η ≠ 0) (T : P →ₗ[F] P) (v : P)
    (image : ∀ u, ∃ s : V, T (axis η u) = conv s v) :
    Module.finrank F (LinearMap.ker (T - LinearMap.id)) ≤ 7 := by
  let E : Submodule F P := LinearMap.ker (T - LinearMap.id)
  let W : Submodule F P := LinearMap.range (axis η)
  have hinj : Function.Injective (axis η) := by
    intro u w h
    simpa only [leading_axis η hη] using congrArg leading h
  have dimW : Module.finrank F W = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_fin_fun]
  have hinter : (E ⊓ W : Submodule F P) ≤ Submodule.span F {axis η (leading v)} := by
    rintro _ ⟨h, u, rfl⟩
    obtain ⟨s,hs⟩ := image u
    have heq : T (axis η u) = axis η u := sub_eq_zero.mp h
    have hlead : leading (conv s v) = u := by rw [← hs,heq,leading_axis η hη]
    rcases leading_multiple s v with hz | hv
    · rw [← hlead,hz,map_zero]
      exact Submodule.zero_mem _
    · rw [← hlead,hv]
      exact Submodule.subset_span (Set.mem_singleton _)
  have ds : Module.finrank F (Submodule.span F {axis η (leading v)}) ≤ 1 := by
    simpa using (finrank_span_le_card ({axis η (leading v)} : Set P) (R := F))
  have hi := (Submodule.finrank_mono hinter).trans ds
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (K := F) E W
  have ht : Module.finrank F (E ⊔ W : Submodule F P) ≤ 9 := by
    have z := Submodule.finrank_le (E ⊔ W : Submodule F P)
    simpa [P,V,Module.finrank_pi_fintype,Module.finrank_fin_fun,Finset.sum_const] using z
  change Module.finrank F E ≤ 7
  omega

/-- Multiplication by t on the generated output module X has kernel dimension
at most the number of generators. Modulo tX the generator span already covers. -/
theorem socle_bound {L N : Type*} [Field L] [AddCommGroup N] [Module L N]
    [FiniteDimensional L N] (t : N →ₗ[L] N) (D : Submodule L N) (s : Nat)
    (h : LinearMap.range t ⊔ D = ⊤) (hd : Module.finrank L D ≤ s) :
    Module.finrank L (LinearMap.ker t) ≤ s := by
  have hc := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range t) D
  rw [h, finrank_top] at hc
  have ht := LinearMap.finrank_range_add_finrank_ker t
  omega

/-- Bounding fixed vectors on a single three-dimensional subspace gives a
codimension bound on the whole split block. -/
theorem fixed_bound {L N : Type*} [Field L] [AddCommGroup N] [Module L N]
    [FiniteDimensional L N] (E W : Submodule L N) (s : Nat)
    (hw : Module.finrank L W = 3)
    (hi : Module.finrank L (E ⊓ W : Submodule L N) ≤ s) :
    Module.finrank L E + 3 ≤ Module.finrank L N + s := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq E W
  have ht := Submodule.finrank_le (E ⊔ W : Submodule L N)
  omega

#print axioms socle_bound
#print axioms fixed_bound
#print axioms leading_multiple
#print axioms leading_axis
#print axioms fixed_dim
end CubicSplitDefect
