import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A Littlewood–Offord bound for weighted Boolean sums. Flipping the
negative coordinates puts each level in a Boolean-lattice antichain
on the nonzero coordinates. -/

namespace LogRank.CubeSliceCount

open Finset

noncomputable section

variable {I : Type*} [Fintype I]

/-- The ordinary weighted sum, with false interpreted as zero. -/
def value (w : I → ℝ) (z : I → Bool) : ℝ := ∑ i, if z i then w i else 0

def support (w : I → ℝ) : Finset I := univ.filter fun i ↦ w i≠0

/-- On negative coordinates the chosen bit is reversed. -/
private def oriented (c : ℝ) (v : Bool) := if c<0 then !v else v

private def selected (w : I → ℝ) (z : I → Bool) : Finset (support w) := by
  classical
  exact univ.filter fun i ↦ oriented (w i.val) (z i.val)

private theorem bit_le (c : ℝ) (u v : Bool) (incl : oriented c u=true → oriented c v=true) :
    (if u then c else 0) ≤ (if v then c else 0) := by
  cases u <;> cases v <;> by_cases hc:c<0 <;> simp_all [oriented]
  linarith

private theorem bit_lt (c : ℝ) (nz : c≠0) (u v : Bool)
    (left : oriented c u≠true) (right : oriented c v=true) :
    (if u then c else 0) < (if v then c else 0) := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · cases u <;> cases v <;> simp_all [oriented]
  · cases u <;> cases v <;> simp_all [oriented,not_lt_of_ge pos.le]

/-- Strict containment after the sign flips forces strict inequality of
the weighted sums. Zero-coordinate bits do not affect the comparison. -/
private theorem strict (w : I → ℝ) (u v : I → Bool)
    (sub : selected w u ⊂ selected w v) : value w u < value w v := by
  classical
  apply Finset.sum_lt_sum
  · intro i _
    by_cases nz:w i=0
    · simp [nz]
    · let j : support w := ⟨i,mem_filter.mpr ⟨mem_univ i,nz⟩⟩
      apply bit_le
      intro hi
      have inU : j∈selected w u := mem_filter.mpr ⟨mem_univ _,hi⟩
      exact (mem_filter.mp (sub.1 inU)).2
  · obtain ⟨j,hv,hu⟩ := exists_of_ssubset sub
    have pos : oriented (w j.val) (v j.val)=true := (mem_filter.mp hv).2
    have neg : oriented (w j.val) (u j.val)≠true := fun h ↦ hu (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact ⟨j.val,mem_univ _,bit_lt _ (mem_filter.mp j.property).2 _ _ neg pos⟩

/-- At a single value of the sum there are at most a middle layer's
worth of choices on the nonzero coordinates. -/
theorem one_level (w : I → ℝ) (a : ℝ) (H : Finset (I → Bool))
    (level : ∀ z∈H,value w z=a) :
    H.card ≤ 2^(Fintype.card I-(support w).card) * (support w).card.choose ((support w).card/2) := by
  classical
  let A := support w
  let Z := univ \ A
  let F := H.image (selected w)
  have chain : IsAntichain (·⊆·) F.toSet := by
    intro s hs t ht different sub
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    have less := strict w u v (ssubset_of_subset_of_ne sub different)
    rw [level u hu,level v hv] at less
    exact lt_irrefl _ less
  let code (z : I → Bool) : (Z → Bool) × Finset A := (fun i ↦ z i.val,selected w z)
  have inject : Function.Injective code := by
    intro u v equal
    funext i
    by_cases hi:i ∈ A
    · let j : A := ⟨i,hi⟩
      have memEq := congrArg (fun z : (Z→Bool)×Finset A ↦ j∈z.2) equal
      have oe : (oriented (w i) (u i)=true) ↔ (oriented (w i) (v i)=true) := by
        simpa only [code,selected,mem_filter,mem_univ,true_and,eq_iff_iff,j] using memEq
      cases hu:u i <;> cases hv:v i <;> by_cases h:w i<0 <;> simp_all [oriented]
    · exact congrFun (congrArg Prod.fst equal) (⟨i,mem_sdiff.mpr ⟨mem_univ i,hi⟩⟩ : Z)
  have covers (z : I→Bool) (hz : z∈H) : code z ∈ (univ : Finset (Z→Bool)) ×ˢ F :=
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩
  have count := card_le_card_of_injOn code covers (fun _ _ _ _ h ↦ inject h)
  have bound : F.card ≤ A.card.choose (A.card/2) := by simpa only [Fintype.card_coe] using chain.sperner
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at count
  have free : Z.card=Fintype.card I-A.card := by
    change (univ \ A).card = _
    rw [card_sdiff (subset_univ A),card_univ]
  rw [free] at count
  exact count.trans (Nat.mul_le_mul_left _ bound)

/-- A family of distinct bit patterns attaining at most two prescribed
values has at most two middle layers times the free-coordinate choices. -/
theorem two_levels (w : I → ℝ) (a b : ℝ) (H : Finset (I → Bool))
    (allowed : ∀ z∈H,value w z=a ∨ value w z=b) :
    H.card ≤ 2^(Fintype.card I-(support w).card) * 2 * (support w).card.choose ((support w).card/2) := by
  classical
  let L := H.filter fun z ↦ value w z=a
  let R := H.filter fun z ↦ value w z=b
  have covers : H ⊆ L∪R := by
    intro z hz
    rcases allowed z hz with e|e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,e⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz,e⟩))
  have l := one_level w a L (fun _ h ↦ (mem_filter.mp h).2)
  have r := one_level w b R (fun _ h ↦ (mem_filter.mp h).2)
  calc H.card ≤ (L∪R).card := card_le_card covers
       _ ≤ L.card+R.card := card_union_le ..
       _ ≤ _ := (Nat.add_le_add l r).trans_eq (by ring)

end
end LogRank.CubeSliceCount
