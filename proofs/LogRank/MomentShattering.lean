import proofs.LogRank.StandardMonomialBasis
import Mathlib.Combinatorics.SetFamily.Shatter

/-! A selected square-free standard monomial certifies a full Boolean
cube on its support. Independence of all divisors survives passage to
the observed restrictions, so there must be a distinct observation for
every subset. -/

namespace LogRank.MomentShattering

open Finset BooleanMomentSpace StandardMonomialBasis

noncomputable section

variable {I Y : Type*} [Fintype I] [Fintype Y] [DecidableEq I]

omit [Fintype I] in
/-- If all monomials supported in T are independent, observing those
coordinates alone still gives every pattern. -/
theorem projection_of_independent (p : Y → Finset I) (T : Finset I)
    (indep : LinearIndependent ℝ (fun s : T.powerset ↦ mono p s.val)) :
    univ.image (fun y ↦ p y ∩ T) = T.powerset := by
  classical
  let P := univ.image (fun y ↦ p y ∩ T)
  let q (y : Y) : P := ⟨p y ∩ T,mem_image_of_mem _ (mem_univ _)⟩
  let pull : (P → ℝ) →ₗ[ℝ] (Y → ℝ) := {
    toFun := fun f y ↦ f (q y)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let v (s : T.powerset) := mono (Subtype.val : P → Finset I) s.val
  have factors : pull ∘ v = (fun s : T.powerset ↦ mono p s.val) := by
    funext s y
    simp [pull,v,q,mono,subset_inter_iff,mem_powerset.mp s.property]
  have on_patterns : LinearIndependent ℝ v := LinearIndependent.of_comp pull (factors ▸ indep)
  have enough := on_patterns.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at enough
  apply eq_of_subset_of_card_le _ enough
  intro s hs
  obtain ⟨y,_,rfl⟩ := mem_image.mp hs
  exact mem_powerset.mpr inter_subset_right

/-- The realized patterns on the support of a retained monomial form the
entire powerset, with no assumptions on repetitions in the input data. -/
theorem projection_eq (p : Y → Finset I) (T : Finset I) (selected : T ∈ family p) :
    univ.image (fun y ↦ p y ∩ T) = T.powerset := by
  classical
  let F := (family p).filter (fun s ↦ s.card ≤ T.card)
  let includeSubset (s : T.powerset) : F :=
    ⟨s.val,mem_filter.mpr ⟨down_closed p (mem_powerset.mp s.property) selected,
      card_le_card (mem_powerset.mp s.property)⟩⟩
  have inject : Function.Injective includeSubset := fun s t e ↦ Subtype.ext (congrArg (fun z : F ↦ z.val) e)
  exact projection_of_independent p T ((degree_independent p T.card).comp includeSubset inject)

theorem witness (p : Y → Finset I) (T : Finset I) (selected : T∈family p)
    (b : Finset I) (sub : b⊆T) : ∃ y, p y ∩ T=b := by
  have realized := mem_powerset.mpr sub
  rw [←projection_eq p T selected] at realized
  obtain ⟨y,_,equal⟩ := mem_image.mp realized
  exact ⟨y,equal⟩

theorem shatters (p : Y → Finset I) (T : Finset I) (selected : T∈family p) :
    (univ.image p).Shatters T := by
  intro b sub
  obtain ⟨y,eqn⟩ := witness p T selected b sub
  exact ⟨p y,mem_image_of_mem _ (mem_univ _),(inter_comm T _).trans eqn⟩

/-- Choose distinct original input labels for all Boolean assignments on T. -/
theorem cube (p : Y → Finset I) (T : Finset I) (selected : T∈family p) :
    ∃ f : (T → Bool) ↪ Y, ∀ a (i : T), i.val∈p (f a) ↔ a i=true := by
  classical
  let mask (a : T → Bool) := (univ.filter (fun i : T ↦ a i=true)).image Subtype.val
  have mask_mem (a : T → Bool) (i : T) : i.val∈mask a ↔ a i=true := by
    simp [mask]
  have sub (a : T → Bool) : mask a ⊆ T := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact u.property
  choose name describes using (fun a ↦ witness p T selected (mask a) (sub a))
  have reads (a : T → Bool) (i : T) : i.val∈p (name a) ↔ a i=true := by
    rw [←mask_mem, ←describes, mem_inter]
    exact ⟨fun h ↦ ⟨h,i.property⟩,And.left⟩
  have inject : Function.Injective name := by
    intro a b same
    funext i
    have equal : (a i=true) ↔ (b i=true) := (reads a i).symm.trans (same ▸ reads b i)
    cases ha : a i <;> cases hb : b i <;> simp_all
  exact ⟨⟨name,inject⟩,reads⟩

end
end LogRank.MomentShattering
