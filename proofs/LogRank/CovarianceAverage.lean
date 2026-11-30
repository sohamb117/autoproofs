import proofs.LogRank.CovarianceCorners
import proofs.LogRank.CovarianceBlockProtocol

/-! Averaging the column variance deficits retains half the columns
before exact rank-based cleanup. Both estimates also cover B=0. -/

namespace LogRank.CovarianceAverage

open Finset Matrix IntegerVarianceFloor

private theorem half_good {Y : Type*} [Fintype Y] (D : Y→ℤ) (B : ℕ)
    (nonneg : ∀ y,0≤D y) (average : 2*(∑ y,D y)≤(B:ℤ)*Fintype.card Y) :
    Fintype.card Y≤2*(Finset.univ.filter (fun y ↦ D y≤(B:ℤ))).card := by
  classical
  let G := Finset.univ.filter (fun y ↦ D y≤(B:ℤ))
  let U := Finset.univ.filter (fun y ↦ ¬D y≤(B:ℤ))
  have partition : G.card+U.card=Fintype.card Y := by
    simpa only [Finset.card_univ] using Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ)
      (fun y ↦ D y≤(B:ℤ))
  have low : (U.card:ℤ)*((B:ℤ)+1)≤∑ y,D y := calc
    _ = ∑ _y∈U,((B:ℤ)+1) := by simp [mul_add]
    _ ≤ ∑ y∈U,D y := Finset.sum_le_sum (fun y hy ↦ by have h := (Finset.mem_filter.mp hy).2; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ ↦ nonneg y)
  have noMore : 2*(U.card:ℤ)≤(Fintype.card Y:ℤ) := by
    by_contra notLe
    have high : (Fintype.card Y:ℤ)≤2*(U.card:ℤ) := by omega
    have store := mul_le_mul_of_nonneg_left high (Int.natCast_nonneg B)
    have twice := ((mul_le_mul_of_nonneg_left low (by decide : (0:ℤ)≤2)).trans average).trans store
    rw [show (B:ℤ)*(2*(U.card:ℤ))=2*((U.card:ℤ)*B) by ring,mul_add,mul_one,mul_add] at twice
    omega
  have cap : 2*U.card≤Fintype.card Y := by exact_mod_cast noMore
  change Fintype.card Y≤2*G.card
  omega

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y] {T : I→Type*} [∀ i,Fintype (T i)]

/-- An average bound on twice the deficit yields an exact rectangle
with at most a factor two extra loss in column density. -/
theorem corner [Nonempty I] [Nonempty X] (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (b t B : ℕ) (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (average : 2*(∑ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤
      (B:ℤ)*Fintype.card Y)
    (budget : 2*t*(M.map (Int.castRingHom ℝ)).rank*CovarianceCorners.rowErrors (Fintype.card X) B≤Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤(2*b)*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  classical
  let D (y : Y) := 2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y))
  let G := Finset.univ.filter (fun y ↦ D y≤(B:ℤ))
  have nonneg (y : Y) : 0≤D y := by
    let h (i : I) (x : X) := H i (pat i x) y
    have total : IntegerCovarianceRigid.total h (offset y)=fun x ↦ M x y := funext (fun x ↦ (decomp x y).symm)
    have bound := IntegerCovarianceRigid.variance_le h (offset y) (by rw [total]; exact fun x ↦ binary x y)
    rw [total] at bound
    exact mul_nonneg (by decide) (sub_nonneg.mpr bound)
  have density := half_good D B nonneg average
  let N := M.submatrix id (Subtype.val : G→Y)
  have ranks : (N.map (Int.castRingHom ℝ)).rank ≤ (M.map (Int.castRingHom ℝ)).rank :=
    IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) id (Subtype.val : G→Y)
  have fit := Nat.mul_le_mul_right (CovarianceCorners.rowErrors (Fintype.card X) B) (Nat.mul_le_mul_left (2*t) ranks)
  obtain ⟨L,Q,hL,hQ,good⟩ := CovarianceCorners.corner N pat
    (fun i v y ↦ H i v y.val) (fun y ↦ offset y.val) (fun x y ↦ binary x y.val)
    (fun x y ↦ decomp x y.val) b t B blocks patterns (fun y ↦ (Finset.mem_filter.mp y.property).2)
    (fit.trans budget)
  let emb := Function.Embedding.subtype (·∈G)
  refine ⟨L,Q.map emb,hL,?_,?_⟩
  · rw [Finset.card_map]
    rw [Fintype.card_coe] at hQ
    change Fintype.card Y≤2*G.card at density
    exact density.trans ((Nat.mul_le_mul_left 2 hQ).trans_eq (Nat.mul_assoc ..).symm)
  · intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hy
    exact good k hk

/-- The same criterion expressed directly as a single sum of ordered
cross-block covariances over all columns. -/
theorem corner_cross [DecidableEq I] [Nonempty I] [Nonempty X] (M : Matrix X Y ℤ) (pat : ∀i,X→T i)
    (H : ∀i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (b t B : ℕ) (blocks : Fintype.card I≤b) (patterns : ∀ i,Fintype.card (T i)≤t)
    (average : -4*(∑ y,CovarianceBlockProtocol.cross (fun i x ↦ H i (pat i x) y))≤
      (B:ℤ)*Fintype.card Y)
    (budget : 2*t*(M.map (Int.castRingHom ℝ)).rank*CovarianceCorners.rowErrors (Fintype.card X) B≤Fintype.card X) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤(2*b)*Q.card ∧
      ∀ y∈Q,∀ x∈L,∀ z∈L,M x y=M z y := by
  apply corner M pat H offset binary decomp b t B blocks patterns _ budget
  have term (y : Y) : 2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y))=
      -2*CovarianceBlockProtocol.cross (fun i x ↦ H i (pat i x) y) := by
    have e : (fun x ↦ M x y)=(fun x ↦ offset y+∑ i,H i (pat i x) y) := funext (fun x ↦ decomp x y)
    rw [e,CovarianceBlockProtocol.variance_expansion (fun i x ↦ H i (pat i x) y)]
    ring
  simp_rw [term,←Finset.mul_sum]
  exact (by simpa only [←mul_assoc] using average)

end LogRank.CovarianceAverage
