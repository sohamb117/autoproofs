import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Card

namespace DirectSumSubstitution
open Module Submodule

variable {F X Y T J K : Type*} [Field F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] [Fintype T]

/-- If the projections of the listed factors span `X`, eliminate `dim X` independent
terms. When `w t j k` is a product of a `j`-factor and a `k`-factor, every retained
term is still a tensor product. The `vanishing` assumption is the zero cross block
of a tensor direct sum. -/
theorem remove_spanning_axis (x : T → X) (y : T → Y) (w : T → J → K → F)
    (target : J → K → Y) (spanning : Submodule.span F (Set.range x) = ⊤)
    (vanishing : ∀ j k, ∑ t, w t j k • x t = 0)
    (value : ∀ j k, ∑ t, w t j k • y t = target j k) :
    ∃ (keep : Finset T) (v : T → Y),
      keep.card + finrank F X = Fintype.card T ∧
      ∀ j k, ∑ t ∈ keep, w t j k • v t = target j k := by
  classical
  obtain ⟨H,s,inj,sp,ind⟩ := exists_linearIndependent' F x
  letI : Fintype H := Fintype.ofInjective s inj
  let basis : Basis H F X := Basis.mk ind (by rw [sp,spanning])
  let L : X →ₗ[F] Y := basis.constr F (y ∘ s)
  have on_basis (h : H) : L (x (s h)) = y (s h) := by
    have eq : basis h = x (s h) := Basis.mk_apply ..
    rw [← eq]
    exact basis.constr_basis F _ h
  let removed := Finset.univ.image s
  let keep := Finset.univ \ removed
  let v := fun t => y t - L (x t)
  refine ⟨keep,v,?_,?_⟩
  · have size : removed.card = finrank F X := by
      rw [show removed.card = Fintype.card H by simp [removed,Finset.card_image_of_injective _ inj]]
      exact (Module.finrank_eq_card_basis basis).symm
    have partition := Finset.card_sdiff_add_card_eq_card (show removed ⊆ Finset.univ from Finset.subset_univ _)
    simpa [keep,size] using partition
  · intro j k
    have vanish (t : T) (ht : t ∈ removed) : v t=0 := by
      obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp ht
      simp [v,on_basis]
    have concentrated : ∑ t ∈ keep, w t j k • v t = ∑ t, w t j k • v t := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t ht hn
      have member : t ∈ removed := by simpa [keep] using hn
      rw [vanish t member, smul_zero]
    rw [concentrated]
    simp only [v,smul_sub,Finset.sum_sub_distrib,← map_smul,← map_sum,vanishing,map_zero,sub_zero,value]

#print axioms remove_spanning_axis
end DirectSumSubstitution
