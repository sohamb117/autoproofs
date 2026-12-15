import proofs.LogRank.ResidueProtocol

/-! In a near-linear signed rectangle decomposition obtained from independent
columns, the negative summands can conceal the full set-disjointness function. -/

namespace LogRank.CancellationBarrier

open Matrix LogRank.UniversalCompletion LogRank.ResidueProtocol

abbrev I (n : ℕ) := Fin n
abbrev BasisIndex (n : ℕ) := I n ⊕ I n
abbrev Row (n : ℕ) := Finset (I n) ⊕ I n
abbrev Col (n : ℕ) := BasisIndex n ⊕ Finset (I n)

def bit {K : Type*} [Zero K] [One K] {n : ℕ} (x : Finset (I n)) (i : I n) : K :=
  if i ∈ x then 1 else 0

def basis (K : Type*) [Zero K] [One K] (n : ℕ) : Matrix (Row n) (BasisIndex n) K
  | .inl x, .inl i | .inl x, .inr i => bit x i
  | .inr i, .inl j => if i = j then 1 else 0
  | .inr _, .inr _ => 0

def positivePart (K : Type*) [Zero K] [One K] (n : ℕ) : Matrix (BasisIndex n) (Col n) K
  | i, .inl j => if i = j then 1 else 0
  | .inl i, .inr y => bit y i
  | .inr _, .inr _ => 0

def negativePart (K : Type*) [Zero K] [One K] (n : ℕ) : Matrix (BasisIndex n) (Col n) K
  | _, .inl _ => 0
  | .inl _, .inr _ => 0
  | .inr i, .inr y => bit y i

def family (K : Type*) [Ring K] (n : ℕ) : Matrix (Row n) (Col n) K :=
  basis K n * (positivePart K n - negativePart K n)

theorem basis_column {K : Type*} [Ring K] (n : ℕ) (x : Row n) (j : BasisIndex n) :
    family K n x (.inl j) = basis K n x j := by
  simp [family, Matrix.mul_apply, positivePart, negativePart]

theorem string_entry {K : Type*} [Ring K] (n : ℕ) (x y : Finset (I n)) :
    family K n (.inl x) (.inr y) = 0 := by
  simp [family, Matrix.mul_apply, Fintype.sum_sum_type, positivePart, negativePart, basis,
    Finset.sum_neg_distrib]

theorem marker_entry {K : Type*} [Ring K] (n : ℕ) (i : I n) (y : Finset (I n)) :
    family K n (.inr i) (.inr y) = bit y i := by
  simp [family, Matrix.mul_apply, Fintype.sum_sum_type, positivePart, negativePart, basis,
    ite_mul]

theorem boolean_family (n : ℕ) (x : Row n) (y : Col n) :
    family ℤ n x y = 0 ∨ family ℤ n x y = 1 := by
  rcases y with j|y
  · rw [basis_column]
    rcases x with x|i <;> rcases j with j|j <;> simp [basis, bit] <;> tauto
  · rcases x with x|i
    · simp [string_entry]
    · rw [marker_entry]
      by_cases h : i ∈ y <;> simp [bit,h]

/-- The selected 2n columns are independent. Every linear expression in
these columns, including the ternary coefficient vector, is consequently unique. -/
theorem basis_injective {K : Type*} [CommRing K] (n : ℕ) :
    Function.Injective (basis K n).mulVecLin := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  have markers (i : I n) : c (.inl i) = 0 := by
    have h := congrFun hc (.inr i)
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, basis,
      ite_mul] using h
  funext i
  rcases i with i|i
  · exact markers i
  · have h := congrFun hc (.inl {i})
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, basis,
      bit, markers, ite_mul] using h

theorem family_rank {K : Type*} [Field K] (n : ℕ) : (family K n).rank = 2*n := by
  have e := (basis K n).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (basis_injective n), finrank_bot, add_zero,
    Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at e
  have h : (basis K n).rank = 2*n := by simpa [two_mul] using e
  let J : Matrix (Col n) (BasisIndex n) K := fun j i ↦ if j = .inl i then 1 else 0
  have sub : family K n * J = basis K n := by
    ext x i
    simp [J, Matrix.mul_apply, basis_column]
  exact le_antisymm ((Matrix.rank_mul_le_left _ _).trans h.le)
    (h.ge.trans (sub ▸ (Matrix.rank_mul_le_left (family K n) J)))

/-- The negative multiplicity on the string block is the intersection cardinality. -/
theorem negative_count (n : ℕ) (x y : Finset (I n)) :
    (basis ℤ n * negativePart ℤ n) (.inl x) (.inr y) = ((x ∩ y).card : ℤ) := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, basis, negativePart, mul_zero,
    Finset.sum_const_zero, zero_add]
  have e (i : I n) : (bit x i : ℤ) * bit y i = if i ∈ x ∩ y then 1 else 0 := by
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [bit, hx, hy]
  simp only [e, Finset.sum_boole]
  congr 2
  ext i
  simp

def zeroCancellation (n : ℕ) : Matrix (Finset (I n)) (Finset (I n)) ℚ :=
  Matrix.of (fun x y ↦ if (basis ℤ n * negativePart ℤ n) (.inl x) (.inr y) = 0 then 1 else 0)

theorem zero_iff_subset (n : ℕ) (x y : Finset (I n)) :
    ((basis ℤ n * negativePart ℤ n) (.inl xᶜ) (.inr y) = 0) ↔ y ⊆ x := by
  rw [negative_count, Int.natCast_eq_zero, Finset.card_eq_zero]
  constructor
  · intro h i hi
    by_contra hx
    have : i ∈ xᶜ ∩ y := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hx, hi⟩
    simp [h] at this
  · intro h
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i hi
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hi).1) (h (Finset.mem_inter.mp hi).2)

theorem zero_rank (n : ℕ) : (zeroCancellation n).rank = 2^n := by
  classical
  have ker : LinearMap.ker (zeroCancellation n).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have sums (x : Finset (I n)) : ∑ y ∈ x.powerset, c y = 0 := by
      have e := congrFun hc xᶜ
      simpa [zeroCancellation, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ite_mul,
        zero_iff_subset, ← Finset.mem_powerset] using e
    funext x
    change c x = 0
    induction x using Finset.strongInduction with
    | H x ih =>
      have h := sums x
      rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl x))] at h
      have hz : ∑ y ∈ x.powerset.erase x, c y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        exact ih y (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp
          (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩)
      simpa [hz] using h
  have e := (zeroCancellation n).mulVecLin.finrank_range_add_finrank_ker
  rw [ker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_finset, Fintype.card_fin] at e
  exact e

/-- Any protocol deciding if a supplied representation has a negative active
summand already costs n bits on its string-by-string restriction. -/
theorem zero_test_lower (n : ℕ) (p : Protocol (Finset (I n)) (Finset (I n)))
    (hp : ∀ x y, p.eval x y = if (basis ℤ n * negativePart ℤ n) (.inl x) (.inr y) = 0
      then 1 else 0) : n ≤ p.cost := by
  have e : indicator p 1 = zeroCancellation n := by
    ext x y
    by_cases h : (basis ℤ n * negativePart ℤ n) (.inl x) (.inr y) = 0 <;>
      simp [indicator, zeroCancellation, hp, h]
  have h := two_colour_rank_bound p
  rw [e, zero_rank] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)


private theorem finite_column {X B : Type*} [Fintype B] (d : ℕ)
    (h : Fintype.card B ≤ 2^d) (f : X → B → Bool) :
    ∃ p : Protocol X B, p.cost = d+1 ∧ ∀ x b, p.eval x b = if f x b then 1 else 0 := by
  classical
  open LogRank.ModThreeIntersection in
    let enc : B ↪ Word d := ((Fintype.equivFin B).toEmbedding.trans
      (Fin.castLEEmb (by simpa [card_word] using h : Fintype.card B ≤ Fintype.card (Word d)))).trans
        (Fintype.equivFin (Word d)).symm.toEmbedding
    let g (x : X) (w : Word d) := if he : ∃ j, enc j = w then f x he.choose else false
    refine ⟨(sendWord d g).restrict id enc, by rw [Protocol.cost_restrict, sendWord_cost], ?_⟩
    intro x b
    rw [Protocol.eval_restrict, sendWord_eval]
    have hj : ∃ j, enc j = enc b := ⟨b,rfl⟩
    simp only [g, id_eq, dif_pos hj, enc.injective hj.choose_spec]

/-- The original family has a deterministic protocol of logarithmic cost. -/
theorem family_protocol (n d : ℕ) (h : n ≤ 2^d) :
    ∃ p : Protocol (Row n) (Col n), p.cost ≤ d+4 ∧
      ∀ x y, p.eval x y = family ℤ n x y := by
  let bIndex : Col n → Option (BasisIndex n)
    | .inl j => some j
    | .inr _ => none
  let aIndex : Row n → Option (I n)
    | .inl _ => none
    | .inr i => some i
  let fb (x : Row n) : Option (BasisIndex n) → Bool
    | some j => decide (basis ℤ n x j = 1)
    | none => false
  let fa : Col n → Option (I n) → Bool
    | .inr y, some i => decide (i ∈ y)
    | _, _ => false
  have h₁ : Fintype.card (Option (BasisIndex n)) ≤ 2^(d+2) := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ]
    have := Nat.two_pow_pos d
    omega
  have h₂ : Fintype.card (Option (I n)) ≤ 2^(d+1) := by
    simp only [Fintype.card_option, Fintype.card_fin, pow_succ]
    have := Nat.two_pow_pos d
    omega
  obtain ⟨pb,hb,eb⟩ := finite_column (d+2) h₁ fb
  obtain ⟨pa,ha,ea⟩ := finite_column (d+1) h₂ fa
  let p : Protocol (Row n) (Col n) := .bob (fun y ↦ y.isLeft)
    (pb.restrict id bIndex) ((swap pa).restrict aIndex id)
  refine ⟨p, by simp [p, Protocol.cost, Protocol.cost_restrict, swap_cost, ha, hb], ?_⟩
  intro x y
  rcases y with j|y
  · simp only [p, Protocol.eval, Sum.isLeft_inl, if_true, Protocol.eval_restrict, eb,
      bIndex, fb, id_eq, decide_eq_true_eq, basis_column]
    have hbin := boolean_family n x (.inl j)
    rw [basis_column] at hbin
    rcases hbin with h|h <;> simp [h]
  · rcases x with x|i
    · simp [p, Protocol.eval, Protocol.eval_restrict, swap_eval, ea, aIndex, fa, string_entry]
    · by_cases hi : i ∈ y <;>
        simp [p, Protocol.eval, Protocol.eval_restrict, swap_eval, ea, aIndex, fa, marker_entry, bit, hi]


/-- Retain the positive basis columns and all the string columns. -/
abbrev SlimCol (n : ℕ) := I n ⊕ Finset (I n)

def includeCol {n : ℕ} : SlimCol n → Col n
  | .inl i => .inl (.inl i)
  | .inr y => .inr y

def slim (K : Type*) [Ring K] (n : ℕ) : Matrix (Row n) (SlimCol n) K :=
  (family K n).submatrix id includeCol

/-- The positive coefficient rows are indexed by the left copy of [n], and the
negative coefficient rows by the right. Thus this is a 2n-term signed decomposition. -/
def rightFactor (K : Type*) [Ring K] (n : ℕ) : Matrix (BasisIndex n) (SlimCol n) K
  | .inl i, .inl j => if i = j then 1 else 0
  | .inl i, .inr y => bit y i
  | .inr _, .inl _ => 0
  | .inr i, .inr y => -(bit y i)

theorem slim_signed_factor (K : Type*) [Ring K] (n : ℕ) :
    slim K n = basis K n * rightFactor K n := by
  ext x j
  change family K n x (includeCol j) = _
  rw [family, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with i|i <;> rcases j with j|j <;>
    simp [includeCol, positivePart, negativePart, rightFactor, bit]

theorem slim_rank {K : Type*} [Field K] (n : ℕ) : (slim K n).rank = 2*n := by
  let J : Matrix (SlimCol n) (BasisIndex n) K := fun j i ↦
    match i with
    | .inl k => if j = .inl k then 1 else 0
    | .inr k => (if j = .inl k then 1 else 0) - (if j = .inr {k} then 1 else 0)
  have sub : slim K n * J = basis K n := by
    ext x i
    rcases i with k|k
    · simp [Matrix.mul_apply, J, slim, includeCol, basis_column]
    · simp only [Matrix.mul_apply, J, mul_sub, Finset.sum_sub_distrib]
      simp [slim, includeCol, basis_column]
      rcases x with x|i
      · simp [basis, string_entry]
      · by_cases hi : i = k <;> simp [basis, marker_entry, bit, hi]
  have e := (basis K n).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (basis_injective n), finrank_bot, add_zero,
    Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at e
  have h : (basis K n).rank = 2*n := by simpa [two_mul] using e
  refine le_antisymm ?_ (h.ge.trans (sub ▸ (Matrix.rank_mul_le_left (slim K n) J)))
  rw [slim_signed_factor]
  exact (Matrix.rank_mul_le_left _ _).trans h.le

/-- Even unrestricted rank-one summands cannot reduce the number of terms
under 2n. In particular the displayed signed rectangle decomposition is minimum. -/
theorem slim_factor_lower {K T : Type*} [Field K] [Fintype T] (n : ℕ)
    (U : Matrix (Row n) T K) (V : Matrix T (SlimCol n) K) (h : slim K n = U*V) :
    2*n ≤ Fintype.card T := by
  have e := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rwa [← h, slim_rank] at e

theorem slim_protocol (n d : ℕ) (h : n ≤ 2^d) :
    ∃ p : Protocol (Row n) (SlimCol n), p.cost ≤ d+4 ∧
      ∀ x y, p.eval x y = slim ℤ n x y := by
  obtain ⟨p,hc,he⟩ := family_protocol n d h
  exact ⟨p.restrict id includeCol, by rwa [Protocol.cost_restrict],
    fun x y ↦ (Protocol.eval_restrict _ _ _ _ _).trans (he _ _)⟩

/-- An alternative, sign-free decomposition attaining the same minimum:
string rows and marker rows use disjoint families of rectangles. -/
def cleanLeft (K : Type*) [Zero K] [One K] (n : ℕ) : Matrix (Row n) (BasisIndex n) K
  | .inl x, .inl i => bit x i
  | .inr j, .inr i => if j = i then 1 else 0
  | _, _ => 0

def cleanRight (K : Type*) [Zero K] [One K] (n : ℕ) : Matrix (BasisIndex n) (SlimCol n) K
  | .inl i, .inl j | .inr i, .inl j => if i = j then 1 else 0
  | .inl _, .inr _ => 0
  | .inr i, .inr y => bit y i

theorem slim_clean_factor (K : Type*) [Ring K] (n : ℕ) :
    slim K n = cleanLeft K n * cleanRight K n := by
  ext x j
  rcases x with x|i <;> rcases j with j|y <;>
    simp [slim, includeCol, basis_column, string_entry, marker_entry, basis, Matrix.mul_apply,
      Fintype.sum_sum_type, cleanLeft, cleanRight, ite_mul]


/-- Interpret the negative part of the minimum signed decomposition directly
from its signed coefficient matrix. -/
def slimNegative (n : ℕ) : Matrix (BasisIndex n) (SlimCol n) ℤ :=
  Matrix.of (fun k j ↦ max 0 (-(rightFactor ℤ n k j)))

theorem slim_negative_count (n : ℕ) (x y : Finset (I n)) :
    (basis ℤ n * slimNegative n) (.inl x) (.inr y) = ((x ∩ y).card : ℤ) := by
  rw [← negative_count]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  rintro (k|k) _
  all_goals by_cases h : k ∈ y <;> simp [slimNegative, rightFactor, negativePart, bit, h]

/-- At equal, minimum decomposition length 2n, the underlying Boolean function
takes logarithmic communication while the zero test for the negative
multiplicity of its supplied representation needs at least n bits. -/
theorem optimal_cancellation_barrier (n d : ℕ) (h : n ≤ 2^d) :
    (slim ℚ n).rank = 2*n ∧ slim ℤ n = basis ℤ n * rightFactor ℤ n ∧
    slim ℤ n = cleanLeft ℤ n * cleanRight ℤ n ∧
    (∃ p : Protocol (Row n) (SlimCol n), p.cost ≤ d+4 ∧
      ∀ x y, p.eval x y = slim ℤ n x y) ∧
    (∀ p : Protocol (Row n) (SlimCol n), (∀ x y, p.eval x y =
      if (basis ℤ n * slimNegative n) x y = 0 then 1 else 0) → n ≤ p.cost) := by
  refine ⟨slim_rank n, slim_signed_factor _ _, slim_clean_factor _ _, slim_protocol n d h, ?_⟩
  intro p hp
  let q : Protocol (Finset (I n)) (Finset (I n)) := p.restrict Sum.inl Sum.inr
  have hq : n ≤ q.cost := zero_test_lower n q (by
    intro x y
    rw [show q.eval x y = p.eval (.inl x) (.inr y) from Protocol.eval_restrict _ _ _ _ _,
      hp, slim_negative_count, negative_count])
  simpa [q, Protocol.cost_restrict] using hq

end LogRank.CancellationBarrier
