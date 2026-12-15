import proofs.LogRank.IntegerRankReduction
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Field.ZMod

/-! Rank losses in different prime characteristics compete for factors of
one common integer determinant. -/

namespace LogRank.ModularRankDeficit

open Matrix Module

private theorem quotient_size {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    (LinearMap.range A.mulVecLin).toAddSubgroup.index = A.det.natAbs := by
  classical
  have inj : Function.Injective A.mulVecLin := by
    intro v w eqn
    have eqn' := congrArg (fun z ↦ A.adjugate *ᵥ z) eqn
    change A.adjugate *ᵥ (A *ᵥ v)=A.adjugate *ᵥ (A *ᵥ w) at eqn'
    simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at eqn'
    funext i
    exact mul_left_cancel₀ hA (congrFun eqn' i)
  let e := LinearEquiv.ofInjective A.mulVecLin inj
  have eqn := Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e
  change (LinearMap.det A.mulVecLin).natAbs = _ at eqn
  rw [← Matrix.toLin'_apply',LinearMap.det_toLin'] at eqn
  exact eqn.symm

/-- A codimension-s image after reduction modulo p yields a p^s factor of
the integer determinant. This also holds when the determinant vanishes. -/
theorem prime_power {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) (prime : p.Prime) :
    p^(n-(A.map (Int.castRingHom (ZMod p))).rank) ∣ A.det.natAbs := by
  classical
  letI : Fact p.Prime := ⟨prime⟩
  by_cases zero : A.det=0
  · simp [zero]
  let R := A.map (Int.castRingHom (ZMod p))
  let H := LinearMap.range R.mulVecLin
  let reduce : (Fin n → ℤ) →+ (Fin n → ZMod p) :=
    { toFun := fun x i ↦ x i
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp }
  have onto : Function.Surjective reduce := by
    intro x
    refine ⟨fun i ↦ (x i).val,?_⟩
    funext i
    simp [reduce]
  have inclusion : (LinearMap.range A.mulVecLin).toAddSubgroup ≤ H.toAddSubgroup.comap reduce := by
    rintro _ ⟨v,rfl⟩
    refine ⟨reduce v,?_⟩
    funext i
    exact ((Int.castRingHom (ZMod p)).map_mulVec A v i).symm
  have div := AddSubgroup.index_dvd_of_le inclusion
  rw [AddSubgroup.index_comap_of_surjective _ onto,quotient_size A zero] at div
  have dim := H.finrank_quotient_add_finrank
  change finrank (ZMod p) ((Fin n → ZMod p) ⧸ H) + R.rank = _ at dim
  rw [finrank_pi,Fintype.card_fin] at dim
  have eqn : H.toAddSubgroup.index = p^(n-R.rank) := by
    change Nat.card ((Fin n → ZMod p) ⧸ H) = _
    letI := Fintype.ofFinite ((Fin n → ZMod p) ⧸ H)
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]
    congr 1
    omega
  simpa only [eqn] using div

end LogRank.ModularRankDeficit
