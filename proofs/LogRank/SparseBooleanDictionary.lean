import proofs.LogRank.SignSubspaceLookup
import proofs.LogRank.CubeSliceCount
import proofs.LogRank.HigherMomentCount
import proofs.LogRank.QuadraticColumnProtocol

/-! A Boolean matrix represented by sparse real linear combinations of Boolean
coordinates has few distinct columns, even when the coefficients are arbitrary reals. -/

namespace LogRank.SparseBooleanDictionary

open Matrix Finset Submodule QuadraticCoefficientSpace UniversalCompletion

noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

abbrev active (w : I → ℝ) := CubeSliceCount.support w

@[simp] theorem mem_active (w : I → ℝ) (i : I) : i ∈ active w ↔ w i ≠ 0 := by
  classical
  simp [active,CubeSliceCount.support]

/-- The profiles observed on exactly the coordinates in D. -/
def projected (C : X → I → Bool) (D : Finset I) : Finset (D → Bool) := by
  classical
  exact univ.image (fun x i ↦ C x i.val)

/-- Coefficients are not communicated; only the resulting Boolean column must be named. -/
theorem count (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1)
    (C : X → I → Bool) (a : Y → I → ℝ)
    (rep : ∀ x y, (M x y : ℝ) = ∑ i, if C x i then a y i else 0)
    (k : ℕ) (small : ∀ y, (active (a y)).card ≤ k) :
    (univ.image ((M.map (Int.castRingHom ℝ)).col)).card ≤
      BasisErrorPatterns.volume (Fintype.card I) k * 2^k := by
  classical
  let A := M.map (Int.castRingHom ℝ)
  let T := univ.image A.col
  let F := univ.image (fun y ↦ active (a y))
  let E (i : I) (x : X) : ℝ := if C x i then 1 else 0
  let W (D : Finset I) := span ℝ (Set.range (fun i : D ↦ E i.val))
  let part (D : Finset I) := T.filter (fun v ↦ v ∈ W D)
  have member (y : Y) : A.col y ∈ W (active (a y)) := by
    let D := active (a y)
    have eqn : A.col y = ∑ i : D, (a y i.val) • E i.val := by
      funext x
      change (M x y : ℝ) = _
      rw [rep x y]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,E,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_coe_sort D (fun i ↦ if C x i then a y i else 0)]
      apply (Finset.sum_subset (subset_univ D) ?_).symm
      intro i _ hi
      have zi : a y i = 0 := by simpa [D] using hi
      simp [zi]
    rw [eqn]
    apply sum_mem
    intro i _
    exact (W D).smul_mem _ (subset_span ⟨i,rfl⟩)
  have cover : T ⊆ F.biUnion part := by
    intro v hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ y),mem_filter.mpr ⟨hv,member y⟩⟩
  have bound (D : Finset I) (hD : D∈F) : (part D).card ≤ 2^k := by
    obtain ⟨y,_,hy⟩ := mem_image.mp hD
    have sz : D.card≤k := hy ▸ small y
    have dim : Module.finrank ℝ (W D) ≤ D.card := by
      simpa only [Fintype.card_coe] using
        (finrank_range_le_card (R:=ℝ) (fun i : D ↦ E i.val))
    apply le_trans (SignSubspaceLookup.card_in_subspace (part D) (W D)
      (fun _ hv ↦ (mem_filter.mp hv).2) (fun _ ↦ 0) (fun _ ↦ 1) ?_)
      (Nat.pow_le_pow_right (by decide) (dim.trans sz))
    intro v hv x
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    rcases binary x z with h|h <;> simp [A,h]
  have cardF := HigherMomentCount.bounded_volume (univ : Finset I) F k
    (fun _ _ ↦ subset_univ _) (by
      intro D hd
      obtain ⟨y,_,rfl⟩ := mem_image.mp hd
      exact small y)
  change T.card ≤ _
  calc
    _ ≤ ∑ D∈F,(part D).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _D∈F,2^k := sum_le_sum bound
    _ = F.card*2^k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using cardF)

/-- Bob sends a column name, and Alice announces its entry. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1)
    (C : X → I → Bool) (a : Y → I → ℝ)
    (rep : ∀ x y, (M x y : ℝ) = ∑ i, if C x i then a y i else 0)
    (k : ℕ) (small : ∀ y, (active (a y)).card ≤ k) :
    ∃ p : Protocol X Y, p.cost ≤ k*(Nat.clog 2 (Fintype.card I+1)+1)+1 ∧
      ∀ x y, p.eval x y = M x y := by
  classical
  let A := M.map (Int.castRingHom ℝ)
  let F := univ.image A.col
  let d := Nat.clog 2 (Fintype.card I+1)
  have cap : F.card ≤ 2^(k*(d+1)) := by
    have vol := (BasisErrorPatterns.volume_le (Fintype.card I) k).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) _) k)
    calc
      _ ≤ _ := count M binary C a rep k small
      _ ≤ (2^d)^k * 2^k := Nat.mul_le_mul_right _ vol
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; ring
  let tag (y : Y) : F := ⟨A.col y,mem_image_of_mem _ (mem_univ _)⟩
  let next (v : F) : Protocol Y X := .bob (fun x ↦ decide (v.val x=1)) (.leaf 1) (.leaf 0)
  obtain ⟨p,cost,ev⟩ := XorCoverProtocol.announce (k*(d+1)) 1
    (by simpa only [Fintype.card_coe] using cap) tag next (fun _ ↦ le_rfl)
  refine ⟨ResidueProtocol.swap p,by simpa only [ResidueProtocol.swap_cost] using cost,?_⟩
  intro x y
  rw [ResidueProtocol.swap_eval,ev]
  rcases binary x y with h|h <;> simp [next,Protocol.eval,tag,A,h]

/-- Every ordinary-rank Boolean matrix has a dictionary of actual independent
columns of length equal to its real rank. -/
theorem basis (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1) :
    ∃ (f : Fin (M.map (Int.castRingHom ℝ)).rank → Y)
      (a : Y → Fin (M.map (Int.castRingHom ℝ)).rank → ℝ),
      ∀ x y, (M x y : ℝ) = ∑ i, if M x (f i)=1 then a y i else 0 := by
  classical
  let A := M.map (Int.castRingHom ℝ)
  obtain ⟨f,span⟩ := QuadraticColumnProtocol.basis A
  choose a ha using span
  refine ⟨f,a,?_⟩
  intro x y
  have valu := (congrFun (ha y) x).symm
  change (M x y : ℝ) = ∑ i, a y i * (M x (f i) : ℝ) at valu
  rw [valu]
  apply sum_congr rfl
  intro i _
  rcases binary x (f i) with h|h <;> simp [h]

end
end LogRank.SparseBooleanDictionary
