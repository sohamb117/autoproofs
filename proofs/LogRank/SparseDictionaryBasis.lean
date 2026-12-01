import proofs.LogRank.LocalCubePeeling

/-! An actual column basis gives a sparse dictionary in which the basis
labels have singleton coefficient support. Removing all columns with
support at most k therefore removes at least the rank when k is positive. -/

namespace LogRank.SparseDictionaryBasis

open Matrix Finset Submodule LocalCubePeeling
open SparseBooleanDictionary (active mem_active)

variable {X Y : Type*}

/-- An actual independent column at each coordinate, with its unit
coefficient vector in the dictionary. -/
def Based {M : Matrix X Y ℤ} {d : ℕ} (B : Dictionary M d) : Prop :=
  ∃ f : Fin d ↪ Y,
    LinearIndependent ℝ (fun i ↦ (M.map (Int.castRingHom ℝ)).col (f i)) ∧
    (∀ x i, B.bits x i = decide (M x (f i) = 1)) ∧
    ∀ i, B.coeff (f i) = Pi.single i 1

/-- Every Boolean matrix admits a based dictionary of length exactly its rank. -/
theorem basis [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y = 0 ∨ M x y = 1) :
    ∃ B : Dictionary M (M.map (Int.castRingHom ℝ)).rank, Based B := by
  classical
  let A := M.map (Int.castRingHom ℝ)
  have exists_basis : ∃ v : Fin A.rank → X → ℝ,
      (∀ i, v i ∈ Set.range A.col) ∧ span ℝ (Set.range v) = span ℝ (Set.range A.col) ∧
        LinearIndependent ℝ v := by
    rw [A.rank_eq_finrank_span_cols]
    exact Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.col)
  obtain ⟨v,labels,spans,indep⟩ := exists_basis
  choose f hf using labels
  have inj : Function.Injective f := by
    intro i j h
    exact indep.injective (by rw [←hf i, ←hf j, h])
  have coordinates (y : Y) : A.col y ∈ LinearMap.range (Fintype.linearCombination ℝ v) := by
    rw [Fintype.range_linearCombination, spans]
    exact subset_span ⟨y, rfl⟩
  choose a ha using coordinates
  have unit (i : Fin A.rank) : a (f i) = Pi.single i 1 := by
    apply indep.fintypeLinearCombination_injective
    rw [ha, Fintype.linearCombination_apply_single, one_smul, hf]
  let bits (x : X) (i : Fin A.rank) := decide (M x (f i) = 1)
  have rep (x : X) (y : Y) : (M x y : ℝ) = CubeSliceCount.value (a y) (bits x) := by
    have valu := (congrFun (ha y) x).symm
    change (M x y : ℝ) = (∑ i, a y i • v i) x at valu
    rw [valu, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [←hf i]
    rcases binary x (f i) with h|h <;> simp [A, bits, h]
  refine ⟨⟨bits,a,rep⟩, ⟨f,inj⟩, ?_, fun _ _ ↦ rfl, unit⟩
  change LinearIndependent ℝ (fun i ↦ A.col (f i))
  simpa only [hf] using indep

/-- The hard columns exclude all basis labels as soon as singleton supports
qualify for removal. Both sides of the inequality count actual labels. -/
theorem hard_card {d : ℕ} {P : Finset X} {Q : Finset Y} {N : Matrix P Q ℤ}
    (B : Dictionary N d) (based : Based B) (k : ℕ) (hk : 1 ≤ k) :
    (hard B k).card + d ≤ Q.card := by
  classical
  obtain ⟨f,_,_,unit⟩ := based
  have light (i : Fin d) : (f i).val ∉ hard B k := by
    rw [hard_iff, unit]
    have support : active (Pi.single i (1 : ℝ)) = {i} := by
      ext j
      by_cases h : j=i <;> simp [Pi.single_apply, h, Ne.symm, mem_active]
    simpa [support] using (not_lt_of_ge hk)
  let keep (i : Fin d) : ↥(Q \ hard B k) := ⟨(f i).val, mem_sdiff.mpr ⟨(f i).property,light i⟩⟩
  have inj : Function.Injective keep := by
    intro i j h
    apply f.injective
    apply Subtype.ext
    exact congrArg (fun z : ↥(Q \ hard B k) ↦ z.val) h
  have count : d ≤ (Q \ hard B k).card := by
    simpa using Fintype.card_le_of_injective keep inj
  have total := card_sdiff_add_card_eq_card (hard_subset B k)
  omega

open RankCutProtocol (sectionMatrix rk)

/-- A simultaneous peeling step can choose actual independent columns
and actual independent rows of the same section. -/
theorem two_sided (M : Matrix X Y ℤ) (binary : ∀ x y, M x y = 0 ∨ M x y = 1)
    (P : Finset X) (Q : Finset Y) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (B : Dictionary (sectionMatrix M P Q) (rk ℝ M P Q))
      (A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q)),
      Based B ∧ Based A ∧ (hard B k).card + rk ℝ M P Q ≤ Q.card ∧
        (hard A k).card + rk ℝ M P Q ≤ P.card := by
  obtain ⟨B,hB⟩ := basis (sectionMatrix M P Q) (fun x y ↦ binary x.val y.val)
  have cols : ∃ A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q), Based A := by
    have rank_eq : ((sectionMatrix M.transpose Q P).map (Int.castRingHom ℝ)).rank = rk ℝ M P Q :=
      Matrix.rank_transpose (sectionMatrix (M.map (Int.castRingHom ℝ)) P Q)
    rw [←rank_eq]
    exact basis (sectionMatrix M.transpose Q P) (fun y x ↦ binary x.val y.val)
  obtain ⟨A,hA⟩ := cols
  exact ⟨B,A,hB,hA,hard_card B hB k hk,hard_card A hA k hk⟩

end LogRank.SparseDictionaryBasis
