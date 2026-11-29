import Mathlib.Data.Matrix.Rank

/-! The dissociated-column argument of Hambardzumyan, Lovett and Shirley.
All subset sums of a dissociated family are different. Maximality makes its
signed span contain every column. -/

namespace LogRank.SignedDecomposition

open Finset Matrix
variable {X Y G : Type*} [AddCommGroup G]

def Dissociated (f : Y → G) (s : Finset Y) : Prop :=
  ∀ u ⊆ s, ∀ v ⊆ s, (∑ j ∈ u, f j) = ∑ j ∈ v, f j → u = v

private theorem erase_split [DecidableEq Y] (f : Y → G) (j : Y) (u : Finset Y) :
    (∑ a ∈ u.erase j, f a) + (if j ∈ u then f j else 0) = ∑ a ∈ u, f a := by
  by_cases h : j ∈ u
  · simp [h]
  · simp [h]

/-- Every element is a signed subset sum of a maximal dissociated family. -/
theorem exists_signed_family [Fintype Y] (f : Y → G) :
    ∃ s : Finset Y, Dissociated f s ∧ ∀ j, ∃ p ⊆ s, ∃ n ⊆ s,
      f j = (∑ i ∈ p, f i) - ∑ i ∈ n, f i := by
  classical
  let families := (univ : Finset (Finset Y)).filter (Dissociated f)
  have hempty : (∅ : Finset Y) ∈ families := by simp [families, Dissociated]
  obtain ⟨s, hs, hmax⟩ := exists_maximal families ⟨_, hempty⟩
  have hds : Dissociated f s := (mem_filter.mp hs).2
  refine ⟨s, hds, fun j ↦ ?_⟩
  by_cases hj : j ∈ s
  · exact ⟨{j}, singleton_subset_iff.mpr hj, ∅, empty_subset _, by simp⟩
  have hfail : ¬Dissociated f (insert j s) := fun h ↦
    hmax _ (mem_filter.mpr ⟨mem_univ _, h⟩) (ssubset_insert hj)
  unfold Dissociated at hfail
  push_neg at hfail
  obtain ⟨u, hu, v, hv, hsum, hne⟩ := hfail
  let p := u.erase j
  let q := v.erase j
  have hp : p ⊆ s := subset_insert_iff.mp hu
  have hq : q ⊆ s := subset_insert_iff.mp hv
  have heq := (erase_split f j u).trans (hsum.trans (erase_split f j v).symm)
  change (∑ i ∈ p, f i) + (if j ∈ u then f j else 0) =
    (∑ i ∈ q, f i) + (if j ∈ v then f j else 0) at heq
  have diff (hmem : j ∈ u ↔ j ∈ v) : False := by
    have hpq : p = q := hds p hp q hq (add_right_cancel (by simpa only [hmem] using heq))
    apply hne
    ext i
    by_cases hi : i = j
    · simpa [hi] using hmem
    · have h := Finset.ext_iff.mp hpq i
      simpa [p, q, hi] using h
  by_cases hju : j ∈ u <;> by_cases hjv : j ∈ v
  · exact (diff (iff_of_true hju hjv)).elim
  · refine ⟨q, hq, p, hp, ?_⟩
    simp only [hju, hjv, if_true, if_false, add_zero] at heq
    rw [← heq, add_comm]; simp
  · refine ⟨p, hp, q, hq, ?_⟩
    simp only [hju, hjv, if_true, if_false, add_zero] at heq
    rw [heq, add_comm]; simp
  · exact (diff (iff_of_false hju hjv)).elim


variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
private theorem bounded_sum (M : Matrix X Y ℤ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (i : X) (t : Finset Y) : (∑ j ∈ t, M i j) = ((t.filter (fun j ↦ M i j = 1)).card : ℤ) := by
  rw [← Finset.sum_boole]
  apply sum_congr rfl
  intro j _
  rcases hM i j with h | h <;> simp [h]

/-- A rank-r Boolean matrix has at most (s+1)^r subset sums of s selected columns. -/
theorem dissociated_size (K : Type*) [Field K] [CharZero K] (M : Matrix X Y ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (s : Finset Y) (hs : Dissociated M.col s) :
    2 ^ s.card ≤ (s.card + 1) ^ (M.map (Int.castRingHom K)).rank := by
  classical
  let A := M.map (Int.castRingHom K)
  rw [show (M.map (Int.castRingHom K)).rank = A.rank from rfl, A.rank_eq_finrank_span_row]
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose rows hrows using hf
  let code (t : ↥s.powerset) (k) : Fin (s.card + 1) :=
    ⟨(t.val.filter (fun j ↦ M (rows k) j = 1)).card,
      Nat.lt_succ_of_le (card_le_card ((filter_subset _ _).trans (mem_powerset.mp t.property)))⟩
  have inj : Function.Injective code := by
    intro t u htu
    apply Subtype.ext
    apply hs _ (mem_powerset.mp t.2) _ (mem_powerset.mp u.2)
    funext i
    let V : Submodule K (Y → K) :=
      { carrier := {v | (∑ j ∈ t.val, v j) = ∑ j ∈ u.val, v j}
        zero_mem' := by simp
        add_mem' := by
          intro v w hv hw
          change (∑ j ∈ t.val, v j) = ∑ j ∈ u.val, v j at hv
          change (∑ j ∈ t.val, w j) = ∑ j ∈ u.val, w j at hw
          simpa [Finset.sum_add_distrib] using congrArg₂ (· + ·) hv hw
        smul_mem' := by
          intro a v h
          change (∑ j ∈ t.val, v j) = ∑ j ∈ u.val, v j at h
          change (∑ j ∈ t.val, a * v j) = ∑ j ∈ u.val, a * v j
          rw [← Finset.mul_sum, ← Finset.mul_sum, h] }
    have hV : Submodule.span K (Set.range f) ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      rw [← hrows]
      have e := congrArg Fin.val (congrFun htu k)
      change (t.val.filter _).card = (u.val.filter _).card at e
      have eqZ : (∑ j ∈ t.val, M (rows k) j) = ∑ j ∈ u.val, M (rows k) j := by
        simpa only [bounded_sum M hM] using congrArg (Nat.cast : ℕ → ℤ) e
      change (∑ j ∈ t.val, (M (rows k) j : K)) = ∑ j ∈ u.val, (M (rows k) j : K)
      exact_mod_cast eqZ
    rw [hspan] at hV
    have eqK := hV (Submodule.subset_span (Set.mem_range_self i))
    change (∑ j ∈ t.val, (M i j : K)) = ∑ j ∈ u.val, (M i j : K) at eqK
    simp only [Finset.sum_apply, Matrix.col_apply]
    exact_mod_cast eqK
  simpa only [Fintype.card_coe, card_powerset, Fintype.card_fun, Fintype.card_fin]
    using Fintype.card_le_of_injective code inj


/-- Both Boolean factors and the size bound hold simultaneously for the same family. -/
theorem signed_factorization (K : Type*) [Field K] [CharZero K] (M : Matrix X Y ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ s : Finset Y, 2 ^ s.card ≤ (s.card + 1) ^ (M.map (Int.castRingHom K)).rank ∧
      ∃ P Q : Matrix s Y ℤ, (∀ i j, P i j = 0 ∨ P i j = 1) ∧
        (∀ i j, Q i j = 0 ∨ Q i j = 1) ∧
        M = (M.submatrix id (fun k : s ↦ k.val)) * (P - Q) := by
  classical
  obtain ⟨s, hs, hrep⟩ := exists_signed_family M.col
  choose pos hp neg hn heq using hrep
  let P : Matrix s Y ℤ := fun k j ↦ if k.val ∈ pos j then 1 else 0
  let Q : Matrix s Y ℤ := fun k j ↦ if k.val ∈ neg j then 1 else 0
  refine ⟨s, dissociated_size K M hM s hs, P, Q, ?_, ?_, ?_⟩
  · intro i j; by_cases h : i.val ∈ pos j <;> simp [P, h]
  · intro i j; by_cases h : i.val ∈ neg j <;> simp [Q, h]
  · have subsum (i : X) (t : Finset Y) (ht : t ⊆ s) :
        (∑ k : s, M i k.val * (if k.val ∈ t then 1 else 0)) = ∑ k ∈ t, M i k := by
      rw [s.sum_coe_sort (fun k ↦ M i k * (if k ∈ t then 1 else 0))]
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1
      ext k
      simp only [mem_filter]
      exact ⟨And.right, fun hk ↦ ⟨ht hk, hk⟩⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.submatrix_apply, id_eq, P, Q, mul_sub, Finset.sum_sub_distrib]
    rw [subsum _ _ (hp j), subsum _ _ (hn j)]
    simpa only [Finset.sum_apply, Pi.sub_apply, Matrix.col_apply] using congrFun (heq j) i

private theorem square_le_exp (n : ℕ) (hn : 6 ≤ n) : (n + 1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- A coarse explicit polynomial form of the subset-sum inequality. -/
theorem polynomial_size {s r : ℕ} (hs : 2 ^ s ≤ (s + 1) ^ r) : s ≤ (r + 6) ^ 2 := by
  by_cases hr : r = 0
  · subst r
    simp only [pow_zero] at hs
    by_contra! h
    exact (not_lt_of_ge hs) (Nat.one_lt_pow (by omega) (by decide))
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  by_contra! h
  let q := s / r
  have hq : r + 6 ≤ q := (Nat.le_div_iff_mul_le hrpos).2 (by nlinarith)
  have hs' : s < r * (q + 1) := Nat.lt_mul_div_succ s hrpos
  have small : s + 1 < 2 ^ q := by
    apply lt_of_lt_of_le _ (square_le_exp q (by omega))
    have hlt := Nat.mul_lt_mul_of_pos_right (show r < q + 1 by omega) (show 0 < q+1 by omega)
    nlinarith
  have powlt := Nat.pow_lt_pow_left small hr
  rw [← pow_mul] at powlt
  exact (not_lt_of_ge hs) (powlt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self s r)))

/-- An explicit O(r log(r+2)) bound on the number of selected columns. -/
theorem near_linear_size {s r : ℕ} (hs : 2 ^ s ≤ (s + 1) ^ r) :
    s ≤ 2 * r * ((r + 7).log2 + 1) := by
  let d := (r + 7).log2 + 1
  have small := polynomial_size hs
  have hb : r + 7 ≤ 2 ^ d := Nat.lt_log2_self.le
  have ha : s + 1 ≤ (2 ^ d)^2 := le_trans (show s+1 ≤ (r+7)^2 by nlinarith)
    (Nat.pow_le_pow_left hb 2)
  have hc := hs.trans (Nat.pow_le_pow_left ha r)
  rw [← pow_mul, ← pow_mul] at hc
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp at hc
  change s ≤ 2 * r * d
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hc

end LogRank.SignedDecomposition
