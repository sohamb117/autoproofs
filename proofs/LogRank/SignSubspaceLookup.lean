import proofs.LogRank.MultiplicativeFoldProtocol
import proofs.LogRank.LineCubeSpan
import Mathlib.Data.Nat.Log

/-! A real subspace of dimension h contains at most 2^h sign vectors.
A cover of the sign columns gives a one-way exact protocol followed by
one reply bit to make the output public. -/

namespace LogRank.SignSubspaceLookup

open Finset Matrix Submodule UniversalCompletion XorCoverProtocol MultiplicativeFoldProtocol

variable {X Y I K : Type*}

/-- The intersection of a linear subspace and any two-symbol product
set has cardinality at most two to the dimension of the subspace. -/
theorem card_in_subspace [Field K] [Fintype X] (A : Finset (X → K))
    (W : Submodule K (X → K)) (inside : ∀ v ∈ A, v ∈ W)
    (lo hi : X → K) (alphabet : ∀ v ∈ A, ∀ x, v x = lo x ∨ v x = hi x) :
    A.card ≤ 2 ^ Module.finrank K W := by
  classical
  let D : Matrix A X K := fun v ↦ v.val
  obtain ⟨J, size, determines⟩ := LineCubeSpan.information D
  let code (v : A) (x : J) := decide (v.val x.val = lo x.val)
  have inject : Function.Injective code := by
    intro v w eqn
    apply Subtype.ext
    apply determines
    intro x hx
    have same : (v.val x = lo x) ↔ (w.val x = lo x) := by
      simpa only [code,decide_eq_decide] using congrFun eqn (⟨x,hx⟩ : J)
    change v.val x = w.val x
    by_cases vl : v.val x = lo x
    · exact vl.trans (same.mp vl).symm
    · exact ((alphabet v v.property x).resolve_left vl).trans
        ((alphabet w w.property x).resolve_left (fun wl ↦ vl (same.mpr wl))).symm
  have count := Fintype.card_le_of_injective code inject
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at count
  have rk : D.rank ≤ Module.finrank K W := by
    rw [D.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact inside v v.property
  exact count.trans (Nat.pow_le_pow_right (by decide) (size.le.trans rk))

variable [Fintype X] [Fintype Y] [Fintype I]

/-- The distinct sign-valued vectors that occur as columns. -/
noncomputable def columns (M : Matrix X Y ℤ) : Finset (X → ℝ) := by
  classical
  exact univ.image (signMatrix M).col

/-- Each covering subspace contributes at most two raised to its own dimension. -/
theorem card_columns_sum (M : Matrix X Y ℤ) (W : I → Submodule ℝ (X → ℝ))
    (cover : ∀ y, ∃ i, (signMatrix M).col y ∈ W i) :
    (columns M).card ≤ ∑ i, 2 ^ Module.finrank ℝ (W i) := by
  classical
  let part (i : I) := (columns M).filter (fun v ↦ v ∈ W i)
  have covered : columns M ⊆ univ.biUnion part := by
    intro v hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    obtain ⟨i,hi⟩ := cover y
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hv,hi⟩⟩
  apply ((card_le_card covered).trans card_biUnion_le).trans
  apply sum_le_sum
  intro i _
  apply card_in_subspace (part i) (W i) (fun _ hx ↦ (mem_filter.mp hx).2) (fun _ ↦ 1) (fun _ ↦ -1)
  intro v hv x
  obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
  change phase (rowBits M x y) = 1 ∨ phase (rowBits M x y) = -1
  unfold phase
  split <;> simp

theorem card_columns (M : Matrix X Y ℤ) (W : I → Submodule ℝ (X → ℝ)) (h : ℕ)
    (cover : ∀ y, ∃ i, (signMatrix M).col y ∈ W i) (dim : ∀ i, Module.finrank ℝ (W i) ≤ h) :
    (columns M).card ≤ Fintype.card I * 2 ^ h := by
  calc
    _ ≤ ∑ i, 2 ^ Module.finrank ℝ (W i) := card_columns_sum M W cover
    _ ≤ ∑ _i : I, 2 ^ h := sum_le_sum (fun i _ ↦ Nat.pow_le_pow_right (by decide) (dim i))
    _ = _ := by simp

/-- Bob sends an index of his sign column. Alice reads its sign and
announces the output bit. -/
theorem of_columns (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1)
    (b : ℕ) (capacity : (columns M).card ≤ 2^b) :
    ∃ p : Protocol X Y, p.cost ≤ b+1 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  let name (y : Y) : columns M := ⟨(signMatrix M).col y,mem_image_of_mem _ (mem_univ _)⟩
  let read (v : columns M) : Protocol Y X :=
    .bob (fun x ↦ decide (v.val x = -1)) (.leaf 1) (.leaf 0)
  obtain ⟨p,cost,ev⟩ := announce b 1 (by simpa only [Fintype.card_coe] using capacity) name read
    (fun _ ↦ le_rfl)
  refine ⟨ResidueProtocol.swap p,by simpa only [ResidueProtocol.swap_cost] using cost,?_⟩
  intro x y
  rw [ResidueProtocol.swap_eval,ev]
  change (if decide (phase ((M x y : ℤ) : Bit) = -1) = true then (1 : ℤ) else 0) = M x y
  rcases binary x y with eqn | eqn <;> norm_num [eqn,phase]

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1)
    (W : I → Submodule ℝ (X → ℝ)) (h : ℕ) (cover : ∀ y, ∃ i, (signMatrix M).col y ∈ W i)
    (dim : ∀ i, Module.finrank ℝ (W i) ≤ h) (b : ℕ) (capacity : Fintype.card I * 2^h ≤ 2^b) :
    ∃ p : Protocol X Y, p.cost ≤ b+1 ∧ ∀ x y, p.eval x y = M x y :=
  of_columns M binary b ((card_columns M W h cover dim).trans capacity)

theorem protocol_clog (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1)
    (W : I → Submodule ℝ (X → ℝ)) (h : ℕ) (cover : ∀ y, ∃ i, (signMatrix M).col y ∈ W i)
    (dim : ∀ i, Module.finrank ℝ (W i) ≤ h) :
    ∃ p : Protocol X Y, p.cost ≤ Nat.clog 2 (Fintype.card I)+h+1 ∧ ∀ x y, p.eval x y = M x y := by
  apply protocol M binary W h cover dim
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

end LogRank.SignSubspaceLookup
