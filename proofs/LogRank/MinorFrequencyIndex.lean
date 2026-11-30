import proofs.LogRank.MinorFrequencyDescent
import proofs.LogRank.RankWidthIncidence

/-! The complete subset–coordinate incidence matrix defeats the sparse
bordered-minor test. An unobserved bit can be flipped while keeping the
entire row of the Schur predictor fixed. -/

namespace LogRank.MinorFrequencyIndex

open Matrix Finset BorderedMinorFrequency

variable {Y I : Type*} [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

abbrev lookup (Y K : Type*) [Field K] := (RankWidthIncidence.incidence Y).map (Int.castRingHom K)

private def flip (y : Y) (x : Y → Bool) : Y → Bool := fun z ↦ if z=y then !(x z) else x z

omit [Fintype Y] in
private theorem flip_injective (y : Y) : Function.Injective (flip y) := by
  apply Function.LeftInverse.injective (g:=flip y)
  intro x
  ext z
  by_cases h : z=y <;> simp [flip,h]

/-- An unselected column has nonzero residual on at least half of all rows,
regardless of the invertibility of the anchor. -/
theorem column_lower (K : Type*) [Field K] [DecidableEq K] (v : Anchor I (Y→Bool) Y)
    (y : Y) (outside : ∀ i,v.2 i≠y) :
    let W := SchurWindowRank.residual (lookup Y K) v.1 v.2
    Fintype.card (Y→Bool) ≤ 2*(univ.filter (fun x ↦ W x y≠0)).card := by
  classical
  let M := lookup Y K
  let W := SchurWindowRank.residual M v.1 v.2
  let D := (M.submatrix v.1 v.2)⁻¹ * M.submatrix v.1 id
  let pred (x : Y→Bool) := ((M.submatrix id v.2)*D) x y
  have formula (x) : W x y=M x y-pred x := by simp only [W,SchurWindowRank.residual,pred,D,SchurWindowRank.pivot,Matrix.mul_assoc,Matrix.sub_apply]
  have unchanged (x : Y→Bool) (i : I) : M (flip y x) (v.2 i) = M x (v.2 i) := by
    simp [M,lookup,RankWidthIncidence.incidence,flip,outside i]
  have same (x : Y→Bool) : pred (flip y x)=pred x := by
    simp only [pred,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,unchanged]
  have differs (x : Y→Bool) : M (flip y x) y≠M x y := by
    cases h : x y <;> simp [M,lookup,RankWidthIncidence.incidence,flip,h]
  have paired (x : Y→Bool) (z : W x y=0) : W (flip y x) y≠0 := by
    intro eqn
    rw [formula,sub_eq_zero] at z eqn
    exact differs x (eqn.trans ((same x).trans z.symm))
  let Z := univ.filter (fun x ↦ W x y=0)
  let N := univ.filter (fun x ↦ W x y≠0)
  have sub : Z.image (flip y) ⊆ N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,paired x (mem_filter.mp hx).2⟩
  have cap := card_le_card sub
  rw [card_image_of_injective _ (flip_injective y)] at cap
  have total : Z.card+N.card=Fintype.card (Y→Bool) := (filter_card_add_filter_neg_card_eq_card _).trans card_univ
  change Fintype.card (Y→Bool) ≤ 2*N.card
  omega

/-- At least (n−t)/(2n) of all entries extend an invertible t-pivot to a
nonsingular bordered minor. No restrictions on the ordered anchor lists
beyond nonvanishing determinant are needed. -/
theorem extensions_lower (K : Type*) [Field K] [DecidableEq K] (v : Anchor I (Y→Bool) Y)
    (pivot : ((lookup Y K).submatrix v.1 v.2).det≠0) :
    (Fintype.card Y-Fintype.card I)*Fintype.card (Y→Bool) ≤ 2*extensions (lookup Y K) v := by
  classical
  let M := lookup Y K
  let W := SchurWindowRank.residual M v.1 v.2
  let col (y : Y) := (univ.filter (fun x ↦ W x y≠0)).card
  let unused := univ \ (univ.image v.2)
  have cardUnused : Fintype.card Y-Fintype.card I ≤ unused.card := by
    have used : (univ.image v.2).card ≤ Fintype.card I := card_image_le.trans_eq card_univ
    rw [show unused.card = Fintype.card Y-(univ.image v.2).card by simp only [unused,card_sdiff (subset_univ _),card_univ]]
    omega
  have support_eq : ∑ y,col y = extensions M v := calc
    _ = ∑ y,∑ x,if W x y≠0 then (1:ℕ) else 0 := by simp only [col,sum_boole,Nat.cast_id]
    _ = ∑ x,∑ y,if W x y≠0 then (1:ℕ) else 0 := sum_comm
    _ = ∑ x,SparsePivotDescent.degree W x := by simp only [SparsePivotDescent.degree,sum_boole,Nat.cast_id]
    _ = _ := support M v pivot
  calc
    _ ≤ unused.card * Fintype.card (Y→Bool) := Nat.mul_le_mul_right _ cardUnused
    _ = ∑ _y∈unused,Fintype.card (Y→Bool) := by simp
    _ ≤ ∑ y∈unused,2*col y := by
      apply sum_le_sum
      intro y hy
      apply column_lower K v y
      intro i same
      exact (mem_sdiff.mp hy).2 (mem_image.mpr ⟨i,mem_univ _,same⟩)
    _ ≤ ∑ y,2*col y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = 2*extensions (lookup Y K) v := by rw [← Finset.mul_sum,support_eq]

/-- Half-rank pivots have extension frequency at least one quarter, already
above the one-eighth entry-density threshold. -/
theorem quarter (K : Type*) [Field K] [DecidableEq K] (v : Anchor I (Y→Bool) Y)
    (pivot : ((lookup Y K).submatrix v.1 v.2).det≠0) (small : 2*Fintype.card I≤Fintype.card Y) :
    Fintype.card (Y→Bool)*Fintype.card Y ≤ 4*extensions (lookup Y K) v := by
  have h := extensions_lower K v pivot
  have nh : Fintype.card Y≤2*(Fintype.card Y-Fintype.card I) := by omega
  calc
    _ ≤ Fintype.card (Y→Bool)*(2*(Fintype.card Y-Fintype.card I)) := Nat.mul_le_mul_left _ nh
    _ = 2*((Fintype.card Y-Fintype.card I)*Fintype.card (Y→Bool)) := by ring
    _ ≤ 2*(2*extensions (lookup Y K) v) := Nat.mul_le_mul_left 2 h
    _ = _ := by ring

/-- For a nonempty coordinate set, no nonempty pivot family meets the raw
minor-frequency condition on the full incidence matrix, for any budget. -/
theorem not_local (K : Type*) [Field K] [DecidableEq K] (positive : 0<Fintype.card Y) (k : ℕ) :
    ¬ MinorFrequencyDescent.Local (lookup Y K) k := by
  classical
  rintro ⟨t,a,d,F,valid,inh,low,den,sparse,mass,_⟩
  let M := lookup Y K
  let cells := Fintype.card (Y→Bool)*Fintype.card Y
  have rank : (lookup Y K).rank = Fintype.card Y := RankWidthIncidence.rank_eq Y K
  rw [rank] at low
  have avg : cells*F.card ≤ 4*∑ v∈F,extensions M v := calc
    _ = ∑ _v∈F,cells := by simp [Nat.mul_comm]
    _ ≤ ∑ v∈F,4*extensions M v := by
      apply sum_le_sum
      intro v hv
      exact quarter K v (mem_filter.mp (valid hv)).2 (by simpa only [Fintype.card_fin] using low)
    _ = _ := (mul_sum ..).symm
  have positiveRows : 0<Fintype.card (Y→Bool) := Fintype.card_pos
  have positiveCount : 0<cells*F.card := Nat.mul_pos (Nat.mul_pos positiveRows positive) (card_pos.mpr inh)
  have impossible : d*(cells*F.card) ≤ (4*a)*(cells*F.card) := calc
    _ ≤ d*(4*∑ v∈F,extensions M v) := Nat.mul_le_mul_left _ avg
    _ = 4*(d*∑ v∈F,extensions M v) := by ring
    _ ≤ 4*(a*cells*F.card) := Nat.mul_le_mul_left 4 mass
    _ = _ := by ring
  have limited := Nat.le_of_mul_le_mul_right impossible positiveCount
  omega

end LogRank.MinorFrequencyIndex
