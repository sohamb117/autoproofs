import Mathlib.Data.Matrix.Rank

/-! A Boolean matrix has a one-way deterministic protocol costing one bit per
dimension of its row space, over any chosen field. The sender transmits actual
entries of the matrix at a fixed list of rows. -/

namespace LogRank.ProfileProtocol

open Matrix
variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

theorem spanning_rows (A : Matrix X Y K) :
    ∃ rows : Fin A.rank → X, ∀ (V : Submodule K (Y → K)),
      (∀ k, A.row (rows k) ∈ V) → ∀ i, A.row i ∈ V := by
  rw [A.rank_eq_finrank_span_row]
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose rows hrows using hf
  refine ⟨rows, fun V hV i ↦ ?_⟩
  have h : Submodule.span K (Set.range f) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    rw [← hrows]
    exact hV k
  rw [hspan] at h
  exact h (Submodule.subset_span ⟨i, rfl⟩)

def bitValue (K : Type*) [Zero K] [One K] (b : Bool) : K := if b then 1 else 0

theorem one_way_bits (M : Matrix X Y Bool) (K : Type*) [Field K] :
    ∃ (rows : Fin (M.map (bitValue K)).rank → X)
      (decode : X → (Fin (M.map (bitValue K)).rank → Bool) → Bool),
      ∀ i j, decode i (fun k ↦ M (rows k) j) = M i j := by
  classical
  let A := M.map (bitValue K)
  obtain ⟨rows, hrows⟩ := spanning_rows A
  let send (j : Y) (k : Fin A.rank) := M (rows k) j
  have same {j j' : Y} (h : send j = send j') (i : X) : M i j = M i j' := by
    let V : Submodule K (Y → K) := LinearMap.eqLocus
      (LinearMap.proj (R := K) (φ := fun _ : Y ↦ K) j) (LinearMap.proj j')
    have hp (k) : A.row (rows k) ∈ V := congrArg (bitValue K) (congrFun h k)
    have hr : bitValue K (M i j) = bitValue K (M i j') := hrows V hp i
    cases h₁ : M i j <;> cases h₂ : M i j' <;> simp_all [bitValue]
  let decode (i : X) (bits : Fin A.rank → Bool) : Bool :=
    if h : ∃ j, send j = bits then M i h.choose else false
  refine ⟨rows, decode, fun i j ↦ ?_⟩
  change decode i (send j) = M i j
  have hj : ∃ k, send k = send j := ⟨j, rfl⟩
  simpa only [decode, dif_pos hj] using same hj.choose_spec i

/-- Injectively indexed Boolean columns admit at most 2^rank distinct column profiles. -/
theorem card_columns {A : Matrix X Y K} (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hi : Function.Injective A.col) : Fintype.card Y ≤ 2 ^ A.rank := by
  classical
  obtain ⟨rows, hrows⟩ := spanning_rows A
  let send (j : Y) (k : Fin A.rank) : Bool := decide (A (rows k) j = 1)
  have inj : Function.Injective send := by
    intro j j' h
    let V : Submodule K (Y → K) := LinearMap.eqLocus
      (LinearMap.proj (R := K) (φ := fun _ : Y ↦ K) j) (LinearMap.proj j')
    have hp (k) : A.row (rows k) ∈ V := by
      change A (rows k) j = A (rows k) j'
      have hbit := congrFun h k
      rcases hA (rows k) j with h₁ | h₁ <;> rcases hA (rows k) j' with h₂ | h₂ <;>
        simp_all [send]
    apply hi
    funext i
    exact hrows V hp i
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    using Fintype.card_le_of_injective send inj

/-- The same cardinal bound for injectively indexed Boolean rows. -/
theorem card_rows {A : Matrix X Y K} (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hi : Function.Injective A.row) : Fintype.card X ≤ 2 ^ A.rank := by
  simpa using card_columns (A := A.transpose) (fun i j ↦ hA j i) hi

end LogRank.ProfileProtocol
