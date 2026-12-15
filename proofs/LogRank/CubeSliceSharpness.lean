import proofs.LogRank.SparseBooleanDictionary
import proofs.LogRank.CubeSliceLower

/-! Two adjacent middle layers realize a dense Boolean row family with
an extra column whose unique expansion in an actual column basis has
no zero coefficient. -/

namespace LogRank.CubeSliceSharpness

open Finset Matrix Submodule CubeSliceCount

noncomputable section

abbrev Axis (m : ℕ) := Fin m ⊕ Fin m

def layers (m : ℕ) : Finset (Finset (Axis m)) := univ.filter (fun A ↦ A.card=m ∨ A.card=m+1)

abbrev Row (m : ℕ) := ↥(layers m)

/-- Complement the membership bits in the second block. -/
def bits {m : ℕ} (A : Finset (Axis m)) : Axis m → Bool
  | .inl i => decide (Sum.inl i ∈ A)
  | .inr i => decide (Sum.inr i ∉ A)

def weight (m : ℕ) : Axis m → ℝ
  | .inl _ => 1
  | .inr _ => -1

def table (m : ℕ) : Matrix (Row m) (Option (Axis m)) ℤ
  | x, none => if x.val.card=m then 0 else 1
  | x, some i => if bits x.val i then 1 else 0

theorem binary (m : ℕ) (x : Row m) (j : Option (Axis m)) :
    table m x j=0 ∨ table m x j=1 := by
  cases j <;> simp only [table] <;> split <;> simp

private theorem nz (m : ℕ) (i : Axis m) : weight m i≠0 := by cases i <;> norm_num [weight]

theorem support_full (m : ℕ) : support (weight m) = univ := by
  ext i
  simp [support,nz]

/-- The signed sum equals the size of the original set minus m. -/
theorem value_eq (m : ℕ) (A : Finset (Axis m)) : value (weight m) (bits A) = (A.card : ℝ)-m := by
  let neg (j : Axis m) : ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) j
  have each (j : Axis m) : (if bits A j then weight m j else 0) =
      (if j∈A then (1:ℝ) else 0)-neg j := by
    cases j with
    | inl i => by_cases h : Sum.inl i∈A <;> simp [bits,weight,neg,h]
    | inr i => by_cases h : Sum.inr i∈A <;> simp [bits,weight,neg,h]
  have offset : ∑ j,neg j = m := by
    rw [Fintype.sum_sum_type]
    simp [neg]
  unfold value
  simp_rw [each]
  rw [sum_sub_distrib,offset]
  simp [sum_boole]

/-- The column indexed by none is exactly the signed combination of
all coordinate columns. -/
theorem extra_value (m : ℕ) (x : Row m) : value (weight m) (bits x.val) = (table m x none : ℝ) := by
  rw [value_eq]
  obtain low|high := (mem_filter.mp x.property).2
  · simp [table,low]
  · simp [table,high]

theorem card_axis (m : ℕ) : Fintype.card (Axis m)=2*m := by simp [Axis,two_mul]

private theorem toggle_value {m : ℕ} (c : Axis m → ℝ) (A : Finset (Axis m))
    (i : Axis m) (fresh : i∉A) :
    value c (bits (insert i A)) - value c (bits A) = weight m i*c i := by
  have changeBit (j : Axis m) :
      (if bits (insert i A) j then c j else 0) - (if bits A j then c j else 0) =
        (if j=i then weight m i*c i else 0) := by
    by_cases eqn : j=i
    · subst j
      cases i <;> simp [bits,weight,fresh]
    · cases j <;> simp [bits,mem_insert,eqn]
  unfold value
  rw [←sum_sub_distrib]
  simp_rw [changeBit]
  simp

/-- Toggling each coordinate between the adjacent layers recovers its
coefficient from any representation of a column on these rows. -/
theorem unique_weights (m : ℕ) (hm : 0<m) (a b : Axis m → ℝ)
    (same : ∀ x : Row m, value a (bits x.val) = value b (bits x.val)) : a=b := by
  funext i
  let allowed := (univ : Finset (Axis m)).erase i
  have enough : m≤allowed.card := by
    rw [show allowed.card = Fintype.card (Axis m)-1 from
      (card_erase_of_mem (mem_univ i)).trans (by rw [card_univ]),card_axis]
    omega
  obtain ⟨A,sub,sz⟩ := allowed.exists_subset_card_eq enough
  have fresh : i∉A := fun hi ↦ (not_mem_erase i univ) (sub hi)
  let lo : Row m := ⟨A,mem_filter.mpr ⟨mem_univ _,Or.inl sz⟩⟩
  let hi : Row m := ⟨insert i A,mem_filter.mpr ⟨mem_univ _,Or.inr (by rw [card_insert_of_not_mem fresh,sz])⟩⟩
  have eqn := congrArg₂ (·-·) (same hi) (same lo)
  change value a (bits (insert i A)) - value a (bits A) =
    value b (bits (insert i A)) - value b (bits A) at eqn
  rw [toggle_value a A i fresh,toggle_value b A i fresh] at eqn
  exact mul_left_cancel₀ (nz m i) eqn

abbrev realTable (m : ℕ) := (table m).map (Int.castRingHom ℝ)

private theorem combination (m : ℕ) (c : Axis m → ℝ) (x : Row m) :
    (∑ j, c j • (realTable m).col (some j)) x = value c (bits x.val) := by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,value,Matrix.col_apply,Matrix.map_apply,Int.coe_castRingHom,table]
  apply sum_congr rfl
  intro j _
  cases bits x.val j <;> simp

theorem independent (m : ℕ) (hm : 0<m) :
    LinearIndependent ℝ (fun i ↦ (realTable m).col (some i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c dep i
  have same : c=0 := by
    apply unique_weights m hm
    intro x
    rw [←combination m c x,dep]
    simp [value]
  exact congrFun same i

theorem extra_combination (m : ℕ) :
    (realTable m).col none = ∑ i, weight m i • (realTable m).col (some i) := by
  funext x
  rw [combination,extra_value]
  rfl

/-- The independent coordinate columns span the entire genuine Boolean
matrix, including the extra column. -/
theorem basis_rank (m : ℕ) (hm : 0<m) : (realTable m).rank=2*m := by
  let B := span ℝ (Set.range (fun i ↦ (realTable m).col (some i)))
  have spans : span ℝ (Set.range (realTable m).col) = B := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      cases j with
      | none =>
        rw [extra_combination]
        apply B.sum_mem
        intro i _
        exact B.smul_mem _ (subset_span ⟨i,rfl⟩)
      | some i => exact subset_span ⟨i,rfl⟩
    · apply span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨some i,rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols,spans,show Module.finrank ℝ B=Fintype.card (Axis m) from
    finrank_span_eq_card (independent m hm),card_axis]

theorem extra_forces_weight (m : ℕ) (hm : 0<m) (c : Axis m → ℝ)
    (rep : (realTable m).col none = ∑ i, c i • (realTable m).col (some i)) : c=weight m := by
  apply unique_weights m hm
  intro x
  rw [←combination m c x,←rep,extra_value]
  rfl

private theorem word_injective (m : ℕ) : Function.Injective (fun x : Row m ↦ bits x.val) := by
  intro x y same
  apply Subtype.ext
  ext i
  have h := congrFun same i
  cases i with
  | inl i => simpa [bits] using h
  | inr i => simpa [bits] using h

/-- Distinct middle-layer rows give distinct patterns on the entire
coefficient support. -/
theorem local_count (m : ℕ) :
    (SparseBooleanDictionary.projected (fun x : Row m ↦ bits x.val) (support (weight m))).card
      = Fintype.card (Row m) := by
  classical
  let D := support (weight m)
  apply (card_image_of_injective univ (f:=fun (x : Row m) (i : D) ↦ bits x.val i.val) ?_).trans card_univ
  intro x y same
  apply word_injective m
  funext i
  have hi : i∈D := by simp [D,support_full]
  exact congrFun same ⟨i,hi⟩

theorem central_le_card (m : ℕ) : m.centralBinom ≤ Fintype.card (Row m) := by
  have sub : (univ : Finset (Axis m)).powersetCard m ⊆ layers m := by
    intro A ha
    exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_powersetCard.mp ha).2⟩
  have count := card_le_card sub
  rw [card_powersetCard,card_univ,card_axis] at count
  exact (Nat.centralBinom_eq_two_mul_choose m).le.trans (count.trans_eq (Fintype.card_coe _).symm)

/-- The cost-H projection-density test holds on the extra column, even
though that column uses exactly H²/2 coordinates for H=2t. -/
theorem dense_extra (t : ℕ) (ht : 0<t) :
    2^(support (weight (t^2))).card ≤ (2*t)*
      (SparseBooleanDictionary.projected (fun x : Row (t^2) ↦ bits x.val) (support (weight (t^2)))).card := by
  rw [local_count,support_full,card_univ,card_axis,pow_mul]
  exact (CubeSliceLower.square_index t ht).trans (Nat.mul_le_mul_left _ (central_le_card _))

def coefficients (m : ℕ) : Option (Axis m) → Axis m → ℝ
  | none => weight m
  | some i => fun j ↦ if j=i then 1 else 0

theorem represented (m : ℕ) (x : Row m) (j : Option (Axis m)) :
    value (coefficients m j) (bits x.val) = (table m x j : ℝ) := by
  classical
  cases j with
  | none => exact extra_value m x
  | some i =>
    unfold value
    have term (j : Axis m) : (if bits x.val j then coefficients m (some i) j else 0) =
        if j=i then (if bits x.val i then 1 else 0) else 0 := by
      by_cases h : j=i
      · subst j; simp [coefficients]
      · simp [coefficients,h]
    simp_rw [term]
    simp [table,apply_ite]

theorem all_dense (t : ℕ) (ht : 0<t) (j : Option (Axis (t^2))) :
    2^(support (coefficients (t^2) j)).card ≤ (2*t)*
      (SparseBooleanDictionary.projected (fun x : Row (t^2) ↦ bits x.val)
        (support (coefficients (t^2) j))).card := by
  classical
  cases j with
  | none => exact dense_extra t ht
  | some i =>
    have sing : support (coefficients (t^2) (some i)) = {i} := by
      ext k
      by_cases h : k=i <;> simp [support,coefficients,h]
    rw [sing,card_singleton,pow_one]
    have live : 0 < Fintype.card (Row (t^2)) := (Nat.centralBinom_pos (t^2)).trans_le (central_le_card _)
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp live
    have atLeast : 1 ≤ (SparseBooleanDictionary.projected (fun y : Row (t^2) ↦ bits y.val) {i}).card :=
      card_pos.mpr ((univ_nonempty_iff.mpr ⟨x⟩).image _)
    simpa using Nat.mul_le_mul (show 2≤2*t by omega) atLeast

/-- The support of the unique extra coefficient vector is exactly H²/2,
and the genuine coordinate columns form a basis of this Boolean matrix. -/
theorem sharpness (t : ℕ) (ht : 0<t) :
    let m := t^2
    LinearIndependent ℝ (fun i ↦ (realTable m).col (some i)) ∧
    (realTable m).rank=2*m ∧
    (∀ c : Axis m → ℝ, (realTable m).col none = ∑ i, c i • (realTable m).col (some i) → c=weight m) ∧
    2*(support (weight m)).card = (2*t)^2 ∧
    ∀ j, 2^(support (coefficients m j)).card ≤ (2*t)*
      (SparseBooleanDictionary.projected (fun x : Row m ↦ bits x.val) (support (coefficients m j))).card := by
  have pos : 0<t^2 := by positivity
  refine ⟨independent _ pos,basis_rank _ pos,extra_forces_weight _ pos,?_,all_dense t ht⟩
  rw [support_full,card_univ,card_axis]
  ring

end
end LogRank.CubeSliceSharpness
