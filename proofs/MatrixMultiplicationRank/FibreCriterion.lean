import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring

/-! A tensor viewed in one direction determines a linear space S of matrices.
Any decomposition into r products puts S in a space spanned by r rank-one
matrices. In the quotient by S, the dimension of the candidate space is at
most r - dim(S). This is the linear algebra behind the finite fibre scan. -/
namespace FibreCriterion

open Submodule Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {r : Nat} {S : Submodule K V}

theorem quotient_dimension {E : Submodule K V} (h : S ≤ E) :
    finrank K (E.map S.mkQ) + finrank K S = finrank K E := by
  have ker : LinearMap.ker (S.mkQ.domRestrict E) = S.comap E.subtype := by
    ext x
    simp [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.domRestrict_apply]
  have d := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict E)
  rw [LinearMap.range_domRestrict, ker, (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at d
  exact d

/-- Every length-r simple decomposition determines a quotient subspace whose
preimage is spanned by the simple points it contains. The dimension inequality
bounds the quotient spaces that have to be examined. -/
theorem necessary_quotient (simple : V → Prop) (u : Fin r → V)
    (hs : ∀ t, simple (u t)) (hS : S ≤ span K (Set.range u)) :
    ∃ Q : Submodule K (V ⧸ S),
      finrank K Q + finrank K S ≤ r ∧
      Q.comap S.mkQ = span K {x | x ∈ Q.comap S.mkQ ∧ simple x} := by
  classical
  let E := span K (Set.range u)
  have dim : finrank K E ≤ r := by
    calc
      _ ≤ (Set.range u).toFinset.card := finrank_span_le_card _
      _ = Fintype.card (Set.range u) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin r) := Fintype.card_range_le _
      _ = r := Fintype.card_fin _
  refine ⟨E.map S.mkQ, ?_, ?_⟩
  · rw [quotient_dimension hS]
    exact dim
  · have pre : (E.map S.mkQ).comap S.mkQ = E := Submodule.comap_map_eq_self (by simpa using hS)
    rw [pre]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨t,rfl⟩
      exact Submodule.subset_span ⟨Submodule.subset_span ⟨t,rfl⟩,hs t⟩
    · exact Submodule.span_le.mpr (fun _ h => h.1)

omit [FiniteDimensional K V] in
theorem slice_containment {X : Type*} [AddCommGroup X] [Module K X]
    (G : X →ₗ[K] V) (u : Fin r → V) (c : Fin r → X → K)
    (h : ∀ x, G x = ∑ t, c t x • u t) :
    LinearMap.range G ≤ span K (Set.range u) := by
  rintro z ⟨x,rfl⟩
  rw [h]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

theorem binary_plane {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (u v x : W) (h : x ∈ span (ZMod 2) ({u,v} : Set W)) :
    x=0 ∨ x=u ∨ x=v ∨ x=u+v := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp h
  have split : ∀ (t : ZMod 2), t=0 ∨ t=1 := by decide
  rcases split a with rfl | rfl <;> rcases split b with rfl | rfl <;> simp

theorem ternary_plane {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]
    (u v x : W) (h : x ∈ span (ZMod 3) ({u,v} : Set W)) :
    ∃ c : ZMod 3, x=c•u ∨ x=c•v ∨ x=c•(u+v) ∨ x=c•(u-v) := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp h
  have split : ∀ (t : ZMod 3), t=0 ∨ t=1 ∨ t=(-1) := by decide
  rcases split a with rfl | rfl | rfl <;> rcases split b with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp [sub_eq_add_neg]⟩
  · exact ⟨-1, by simp⟩
  · refine ⟨-1, Or.inr (Or.inr (Or.inr ?_))⟩
    simp [sub_eq_add_neg,add_comm]
  · refine ⟨-1, Or.inr (Or.inr (Or.inl ?_))⟩
    simp [add_comm]

#print axioms quotient_dimension
#print axioms necessary_quotient
#print axioms slice_containment
#print axioms binary_plane
#print axioms ternary_plane
end FibreCriterion

namespace DenominatorObstruction

/-- If an integer tensor has no r-product decomposition in characteristic p,
any identity for a scalar multiple by D using r integral products requires p|D. -/
theorem prime_divides_scale {I J K : Type*} {r p : Nat} [Fact (Nat.Prime p)]
    (T : I → J → K → ℤ) (D : ℤ)
    (U : Fin r → I → ℤ) (V : Fin r → J → ℤ) (W : Fin r → K → ℤ)
    (identity : ∀ i j k, D * T i j k = ∑ t, U t i * V t j * W t k)
    (no_mod : ¬ ∃ (a : Fin r → I → ZMod p) (b : Fin r → J → ZMod p)
      (c : Fin r → K → ZMod p), ∀ i j k, (T i j k : ZMod p) = ∑ t, a t i*b t j*c t k) :
    (p : ℤ) ∣ D := by
  by_contra h
  have hd : (D : ZMod p) ≠ 0 := fun hD => h ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hD)
  apply no_mod
  refine ⟨fun t i => (U t i : ZMod p), fun t j => (V t j : ZMod p),
    fun t k => (W t k : ZMod p) * (D : ZMod p)⁻¹, ?_⟩
  intro i j k
  have eq := congrArg (Int.castRingHom (ZMod p)) (identity i j k)
  simp only [map_mul, map_sum, Int.coe_castRingHom] at eq
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← eq]
  rw [mul_comm (D : ZMod p) (T i j k : ZMod p), mul_assoc, mul_inv_cancel₀ hd, mul_one]

#print axioms prime_divides_scale

/-- A positive common denominator of the entries of a shorter rational formula
must be divisible by every prime at which no such formula exists. -/
theorem prime_divides_common_denominator {I J K : Type*} {r p : Nat} [hp : Fact (Nat.Prime p)]
    (T : I → J → K → ℤ) (D : ℤ)
    (a : Fin r → I → ℚ) (b : Fin r → J → ℚ) (c : Fin r → K → ℚ)
    (u : Fin r → I → ℤ) (v : Fin r → J → ℤ) (w : Fin r → K → ℤ)
    (hu : ∀ t i, (u t i : ℚ) = (D : ℚ) * a t i)
    (hv : ∀ t j, (v t j : ℚ) = (D : ℚ) * b t j)
    (hw : ∀ t k, (w t k : ℚ) = (D : ℚ) * c t k)
    (formula : ∀ i j k, (T i j k : ℚ) = ∑ t, a t i * b t j * c t k)
    (no_mod : ¬ ∃ (A : Fin r → I → ZMod p) (B : Fin r → J → ZMod p)
      (C : Fin r → K → ZMod p), ∀ i j k, (T i j k : ZMod p) = ∑ t, A t i*B t j*C t k) :
    (p : ℤ) ∣ D := by
  have hpow : (p : ℤ) ∣ D^3 := by
    apply prime_divides_scale T (D^3) u v w _ no_mod
    intro i j k
    apply (Int.cast_injective (α := ℚ))
    push_cast
    rw [formula, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [hu, hv, hw]
    ring
  exact (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hpow

#print axioms prime_divides_common_denominator
end DenominatorObstruction
