import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace HyperplaneCommutator
open LinearMap Module Submodule

variable {F E V W : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- The normalized evaluations on three matrices in a rank-two-normal hyperplane
give two linear maps into ker O / im Q with jointly trivial kernel. -/
theorem nine_m_le_two_r
    (O : E →ₗ[F] W) (P Q : V →ₗ[F] E) (S D : E →ₗ[F] E)
    (surj : Function.Surjective O) (qdim : Function.Injective Q)
    (outdim : finrank F W = 3 * finrank F V)
    (oq : ∀ x, O (Q x) = 0) (osq : ∀ x, O (S (Q x)) = 0)
    (odq : ∀ x, O (D (Q x)) = O (P x))
    (comm : ∀ x, S (D x) = D (S x))
    (indep : ∀ x y, O (S (P x)) = O (P y) → x = 0) :
    9 * finrank F V ≤ 2 * finrank F E := by
  let K := ker O
  let q : V →ₗ[F] K := Q.codRestrict K oq
  let s : V →ₗ[F] K := (S.comp Q).codRestrict K osq
  let d : V →ₗ[F] K := ((D.comp Q) - P).codRestrict K (fun x => by
    change O (D (Q x) - P x) = 0
    rw [map_sub, odq, sub_self])
  let L := range q
  let out := ((L.mkQ).comp s).prod ((L.mkQ).comp d)
  have inj : Function.Injective out := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hs : L.mkQ (s x) = 0 := congrArg Prod.fst hx
    have hd : L.mkQ (d x) = 0 := congrArg Prod.snd hx
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero L).mp hs
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero L).mp hd
    have eqs : Q y = S (Q x) := congrArg Subtype.val hy
    have eqd : Q z = D (Q x) - P x := congrArg Subtype.val hz
    have split : D (Q x) = P x + Q z := by rw [eqd]; abel
    apply indep x y
    calc
      O (S (P x)) = O (S (P x + Q z)) := by simp [osq]
      _ = O (D (S (Q x))) := by rw [← split,comm]
      _ = O (P y) := by rw [← eqs,odq]
  have mapdim := LinearMap.finrank_le_finrank_of_injective inj
  change finrank F V ≤ finrank F ((K ⧸ L) × (K ⧸ L)) at mapdim
  rw [Module.finrank_prod] at mapdim
  have qinj : Function.Injective q := fun _ _ h => qdim (congrArg Subtype.val h)
  have ldim : finrank F L = finrank F V := LinearMap.finrank_range_of_inj qinj
  have codim := L.finrank_quotient_add_finrank
  have ranknull := O.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at ranknull
  change finrank F W + finrank F K = finrank F E at ranknull
  omega

#print axioms nine_m_le_two_r
end HyperplaneCommutator
