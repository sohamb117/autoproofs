import proofs.LogRank.CrossedCubeMoments
import proofs.LogRank.MomentRankPowers

/-! Exact ranks for every product degree of crossed coordinate lookup.
The cube rows contribute a character for each support of the appropriate
parity, and the transpose factor contributes every coordinate direction. -/

namespace LogRank.CrossedHigherRanks

open Matrix Finset Submodule HigherSignMoments CubeMomentSharpness CrossedCubeMoments
open scoped Kronecker

noncomputable section

variable {I X Y U V : Type*}

/-- Number of square-free parities representable by products of d
coordinate signs on a nonempty n-dimensional cube. -/
def layer (n d : ℕ) : ℕ :=
  ∑ k ∈ (range (d+1)).filter (fun k ↦ k%2 = d%2), n.choose k

theorem layer_bounds (n d : ℕ) : n.choose d ≤ layer n d ∧
    layer n d ≤ ∑ k ∈ range (d+1), n.choose k := by
  constructor
  · exact single_le_sum (f := n.choose) (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ Nat.zero_le _)

private def supports (I : Type*) [Fintype I] (d : ℕ) : Finset (Finset I) :=
  univ.filter (fun s ↦ s.card ≤ d ∧ s.card%2 = d%2)

private theorem card_supports [Fintype I] [DecidableEq I] (d : ℕ) :
    (supports I d).card = layer (Fintype.card I) d := by
  classical
  let degrees := (range (d+1)).filter (fun k ↦ k%2 = d%2)
  have maps : (supports I d).toSet.MapsTo Finset.card degrees := by
    intro s hs
    obtain ⟨h,p⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hkd,pk⟩ := mem_filter.mp hk
  have hkd' := mem_range.mp hkd
  have fiber : (supports I d).filter (fun s ↦ s.card=k) = univ.powersetCard k := by
    ext s
    simp only [supports, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨⟨by omega,h ▸ pk⟩,h⟩
  rw [fiber,card_powersetCard,card_univ]

private theorem successor_row (i : I) {d : ℕ} (w : Fin d → I) (x : I → Bool) :
    (raw (cube I) (d+1)).row (Fin.cons i w) x = sign (x i) * (raw (cube I) d).row w x := by
  simp [raw, cube, Matrix.row, Fin.prod_univ_succ]

private theorem present [DecidableEq I] (d : ℕ) (w : Fin d → I) :
    ∃ s : Finset I, s.card ≤ d ∧ s.card%2=d%2 ∧ parity s = (raw (cube I) d).row w := by
  induction d with
  | zero =>
      exact ⟨∅, by simp, by simp, by funext x; simp [parity,raw,Matrix.row]⟩
  | succ d ih =>
      let i := w 0
      let tail := Fin.tail w
      have row (x : I → Bool) : (raw (cube I) (d+1)).row w x =
          sign (x i) * (raw (cube I) d).row tail x := by
        simpa [i,tail,Fin.cons_self_tail] using successor_row (w 0) (Fin.tail w) x
      obtain ⟨s,sz,par,rep⟩ := ih tail
      by_cases hi : i ∈ s
      · have c := card_erase_add_one hi
        refine ⟨s.erase i,by omega,by omega,?_⟩
        funext x
        rw [row,←rep]
        have remove : parity s x = sign (x i) * parity (s.erase i) x := by
          exact (Finset.mul_prod_erase s (fun j ↦ sign (x j)) hi).symm
        rw [remove,←mul_assoc,←pow_two]
        have sq : sign (x i)^2=1 := CubeMomentSharpness.signs i x
        rw [sq,one_mul]
      · refine ⟨insert i s,by rw [card_insert_of_not_mem hi]; omega,
          by rw [card_insert_of_not_mem hi]; omega,?_⟩
        funext x
        rw [row,←rep]
        exact Finset.prod_insert hi

private theorem realize [Fintype I] [DecidableEq I] [Nonempty I] (d : ℕ) (s : Finset I)
    (sz : s.card ≤ d) (par : s.card%2 = d%2) :
    ∃ w : Fin d → I, (raw (cube I) d).row w = parity s := by
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have base : ∃ w : Fin s.card → I, (raw (cube I) s.card).row w = parity s := by
    refine ⟨fun j ↦ (e j).val,?_⟩
    funext x
    exact (e.prod_comp (fun i : s ↦ sign (x i.val))).trans (Finset.prod_coe_sort s (fun i ↦ sign (x i)))
  have pad (k : ℕ) : ∃ w : Fin (s.card+2*k) → I,
      (raw (cube I) (s.card+2*k)).row w = parity s := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      rw [show s.card+2*(k+1)=(s.card+2*k+1)+1 by omega]
      let i : I := Classical.choice inferInstance
      refine ⟨Fin.cons i (Fin.cons i w),?_⟩
      funext x
      rw [successor_row,successor_row,←mul_assoc,←pow_two]
      rw [show sign (x i)^2=1 from CubeMomentSharpness.signs i x,one_mul,hw]
  obtain ⟨k,h⟩ : ∃ k, d = s.card+2*k := ⟨(d-s.card)/2, by omega⟩
  rw [h]
  exact pad k

/-- Exact rank of the coordinate lookup product table. -/
theorem cube_rank (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (d : ℕ) :
    (raw (cube I) d).rank = layer (Fintype.card I) d := by
  classical
  let F := supports I d
  let v (s : F) := parity s.val
  have li : LinearIndependent ℝ v := CubeMomentSharpness.independent Subtype.val Subtype.val_injective
  have same : Set.range (raw (cube I) d).row = Set.range v := by
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨s,sz,p,rep⟩ := present d w
      exact ⟨⟨s,mem_filter.mpr ⟨mem_univ _,sz,p⟩⟩,rep⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨sz,p⟩ := (mem_filter.mp s.property).2
      exact realize d s.val sz p
  rw [Matrix.rank_eq_finrank_span_row,same,finrank_span_eq_card li,Fintype.card_coe]
  exact card_supports d

/-- Tensor products separate degree by degree, including degree zero. -/
theorem tensor [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A : Matrix X Y ℝ) (B : Matrix U V ℝ) (d : ℕ) :
    (raw (A ⊗ₖ B) d).rank = (raw A d).rank * (raw B d).rank := by
  let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ X) (fun _ ↦ U)
  let N := raw A d ⊗ₖ raw B d
  have eqn : raw (A ⊗ₖ B) d = N.submatrix e (Equiv.refl _) := by
    ext w p
    exact Finset.prod_mul_distrib
  rw [eqn,Matrix.rank_submatrix,DenseArbitraryPrimeWitness.rank_kronecker]

/-- Any positive number of word factors realizes each row of transpose
lookup by filling the remaining positions with the all-positive word. -/
theorem transpose_rank (I : Type*) [Fintype I] [DecidableEq I] (d : ℕ) (hd : 0 < d) :
    (raw (cube I).transpose d).rank = Fintype.card I := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let select (w : I → Bool) : Fin (k+1) → (I → Bool) := Fin.cons w (fun _ : Fin k ↦ fun _ : I ↦ false)
  have eqn : (raw (cube I).transpose (k+1)).submatrix select id = (cube I).transpose := by
    ext w i
    simp [raw,cube,select,Fin.prod_univ_succ,sign]
  have lower := IntegerRankReduction.submatrix_le (raw (cube I).transpose (k+1)) select id
  rw [eqn,Matrix.rank_transpose,CubeMomentSharpness.rank] at lower
  exact le_antisymm (Matrix.rank_le_card_width _) lower

/-- The two orientations have identical rank at every positive degree. -/
theorem ranks (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (raw (crossed (Fin n)) d).rank = n * layer n d ∧
      (raw (crossed (Fin n)).transpose d).rank = n * layer n d := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let A := cube (Fin n)
  have c : (raw A d).rank = layer n d := by simpa only [Fintype.card_fin] using cube_rank (Fin n) d
  have t : (raw A.transpose d).rank = n := by simpa only [Fintype.card_fin] using transpose_rank (Fin n) d hd
  constructor
  · change (raw (A ⊗ₖ A.transpose) d).rank = _
    rw [tensor,c,t,Nat.mul_comm]
  · change (raw (A.transpose ⊗ₖ A) d).rank = _
    rw [tensor,t,c]

/-- Extending a parity support by one new coordinate gives the next
degree, with at most d+1 ways to remove the added coordinate. -/
theorem layer_growth (n d : ℕ) :
    (n-d) * layer n d ≤ (d+1) * layer n (d+1) := by
  let D (t : ℕ) := (range (t+1)).filter (fun k ↦ k%2=t%2)
  let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  have mono : (D d).map e ⊆ D (d+1) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hk
    obtain ⟨le,par⟩ := mem_filter.mp hj
    have size := mem_range.mp le
    change j+1 ∈ (range (d+1+1)).filter _
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  calc
    _ = ∑ k ∈ D d, (n-d)*n.choose k := Finset.mul_sum ..
    _ ≤ ∑ k ∈ D d, (d+1)*n.choose (k+1) := by
      apply sum_le_sum
      intro k hk
      have le : k ≤ d := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)
      calc
        _ ≤ (n-k)*n.choose k := Nat.mul_le_mul_right _ (Nat.sub_le_sub_left le n)
        _ = (k+1)*n.choose (k+1) := by rw [Nat.mul_comm,←Nat.choose_succ_right_eq,Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
    _ = ∑ k ∈ (D d).map e, (d+1)*n.choose k := (Finset.sum_map (D d) e (fun k ↦ (d+1)*n.choose k)).symm
    _ ≤ ∑ k ∈ D (d+1), (d+1)*n.choose k := sum_le_sum_of_subset_of_nonneg mono (fun _ _ _ ↦ Nat.zero_le _)
    _ = _ := (Finset.mul_sum ..).symm

/-- A single dimension threshold forces strict growth through degree L
in both product-rank sequences. -/
theorem fast (n K L : ℕ) (large : (K+1)*(L+1) ≤ n) (j : ℕ) (hj : 1 ≤ j) (last : j ≤ L) :
    K*(raw (crossed (Fin n)) j).rank < (raw (crossed (Fin n)) (j+1)).rank ∧
      K*(raw (crossed (Fin n)).transpose j).rank < (raw (crossed (Fin n)).transpose (j+1)).rank := by
  have cap : (K+1)*(j+1) ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ last)).trans large
  rw [Nat.add_mul,one_mul] at cap
  have hn : 0 < n := by omega
  have positive : 0 < layer n j := (Nat.choose_pos (by omega : j ≤ n)).trans_le (layer_bounds n j).1
  have more : K*(j+1) < n-j := by omega
  have strict := (Nat.mul_lt_mul_of_pos_right more positive).trans_le (layer_growth n j)
  have rearrange : K*(j+1)*layer n j = (j+1)*(K*layer n j) := by ring
  rw [rearrange] at strict
  have g : K*layer n j < layer n (j+1) := Nat.lt_of_mul_lt_mul_left strict
  obtain ⟨loL,loR⟩ := ranks n j hn hj
  obtain ⟨hiL,hiR⟩ := ranks n (j+1) hn (Nat.succ_pos _)
  rw [loL,loR,hiL,hiR,and_self, Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left g hn

end
end LogRank.CrossedHigherRanks
