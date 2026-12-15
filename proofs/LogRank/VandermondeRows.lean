import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Field.ZMod

/-! Binary coordinates for the first power moments of short subsets of a field. -/

namespace LogRank.VandermondeRows

/-- The first 2h power moments determine any subset of at most h elements. -/
theorem power_sum_injective {F : Type*} [Field F] (h : ℕ) (U V : Finset F)
    (hU : U.card ≤ h) (hV : V.card ≤ h)
    (hm : ∀ j : Fin (2*h), ∑ x ∈ U, x ^ j.val = ∑ x ∈ V, x ^ j.val) :
    U = V := by
  classical
  let S := U ∪ V
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let point (i : Fin S.card) := (e i).val
  have hp : Function.Injective point := Subtype.val_injective.comp e.injective
  let ind (T : Finset F) (i : Fin S.card) : F := if point i ∈ T then 1 else 0
  have expand (T : Finset F) (hT : T ⊆ S) (j : Fin S.card) :
      Matrix.vecMul (ind T) (Matrix.vandermonde point) j = ∑ x ∈ T, x ^ j.val := by
    let term (x : F) : F := if x ∈ T then x ^ j.val else 0
    calc Matrix.vecMul (ind T) (Matrix.vandermonde point) j
           = ∑ i : Fin S.card, term (e i).val := by
             simp [Matrix.vecMul, dotProduct, ind, point, term, ite_mul]
         _ = ∑ x : S, term x.val := e.sum_comp (fun x : S ↦ term x.val)
         _ = ∑ x ∈ S, term x := Finset.sum_coe_sort S term
         _ = ∑ x ∈ T, x ^ j.val := by
             rw [show (∑ x ∈ S, term x) = ∑ x ∈ S ∩ T, x ^ j.val
               from Finset.sum_ite_mem S T _, Finset.inter_eq_right.mpr hT]
  have hn : S.card ≤ 2*h := by
    have bound := Finset.card_union_le U V
    dsimp [S]
    omega
  have hu : U ⊆ S := Finset.subset_union_left
  have hv : V ⊆ S := Finset.subset_union_right
  have equal : ind U = ind V := by
    apply Matrix.vecMul_injective_iff.mpr
      (Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hp))
    funext j
    change Matrix.vecMul (ind U) (Matrix.vandermonde point) j = Matrix.vecMul (ind V) (Matrix.vandermonde point) j
    rw [expand U hu, expand V hv]
    exact hm ⟨j.val,j.isLt.trans_le hn⟩
  ext x
  by_cases hs : x ∈ S
  · let i := e.symm ⟨x,hs⟩
    have hx : point i = x := by simp [point,i]
    have he := congrFun equal i
    by_cases a : x ∈ U <;> by_cases b : x ∈ V <;> simp_all [ind]
  · exact iff_of_false (fun h ↦ hs (hu h)) (fun h ↦ hs (hv h))

/-- The binary coordinates of the powers with exponents from 0 through 2h−1. -/
noncomputable def encode (F : Type*) [Field F] [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] (h : ℕ) (x : F) :
    (Fin (2*h) × Fin (Module.finrank (ZMod 2) F)) → ZMod 2 :=
  fun j ↦ (Module.finBasis (ZMod 2) F).equivFun (x ^ j.1.val) j.2

theorem encode_sum_injective (F : Type*) [Field F] [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] (h : ℕ) (U V : Finset F)
    (hU : U.card ≤ h) (hV : V.card ≤ h)
    (he : ∑ x ∈ U, encode F h x = ∑ x ∈ V, encode F h x) : U = V := by
  apply power_sum_injective h U V hU hV
  intro j
  apply (Module.finBasis (ZMod 2) F).equivFun.injective
  funext b
  simpa only [map_sum, Finset.sum_apply, encode] using congrFun he (j,b)

end LogRank.VandermondeRows
