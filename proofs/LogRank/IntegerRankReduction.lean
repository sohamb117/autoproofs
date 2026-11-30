import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

/-! Maximal nonsingular minors compare the rank of an integer matrix over
any field to its rank over a characteristic-zero field. -/

namespace LogRank.IntegerRankReduction

open Matrix Submodule

theorem submatrix_le {X Y S T K : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype T] [Field K]
    (M : Matrix X Y K) (x : S → X) (y : T → Y) : (M.submatrix x y).rank ≤ M.rank := by
  rw [← Matrix.eRank_toNat_eq_rank,← Matrix.eRank_toNat_eq_rank]
  apply ENat.toNat_le_toNat (M.eRank_submatrix_le x y)
  exact ne_of_lt (M.eRank_le_card_width.trans_lt (by simp [ENat.card_eq_coe_fintype_card]))

private theorem row_basis {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] (M : Matrix X Y K) :
    ∃ x : Fin M.rank → X, LinearIndependent K (fun i ↦ M.row (x i)) := by
  rw [M.rank_eq_finrank_span_row]
  obtain ⟨v,hv,_,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.row)
  choose x hx using hv
  exact ⟨x,by simpa only [hx] using ind⟩

theorem full_minor {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] (M : Matrix X Y K) :
    ∃ (x : Fin M.rank → X) (y : Fin M.rank → Y), (M.submatrix x y).det ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := row_basis M
  let P := M.submatrix x id
  have px : LinearIndependent K P.row := hx
  have hr : P.rank = M.rank := by rw [P.rank_eq_finrank_span_row,finrank_span_eq_card px,Fintype.card_fin]
  have ex : ∃ y : Fin M.rank → Y, LinearIndependent K (fun i ↦ P.col (y i)) := by
    have e := row_basis P.transpose
    change (∃ y : Fin P.transpose.rank → Y, LinearIndependent K (fun i ↦ P.col (y i))) at e
    have ert : P.transpose.rank = M.rank := (Matrix.rank_transpose P).trans hr
    rw [ert] at e
    exact e
  obtain ⟨y,hy⟩ := ex
  have indep : LinearIndependent K (M.submatrix x y).col := hy
  exact ⟨x,y,isUnit_iff_ne_zero.mp ((M.submatrix x y).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp indep))⟩

theorem cast_rank_le {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (K F : Type*) [Field K] [Field F] [CharZero F] :
    (M.map (Int.castRingHom K)).rank ≤ (M.map (Int.castRingHom F)).rank := by
  classical
  let r := (M.map (Int.castRingHom K)).rank
  obtain ⟨x,y,nonzero⟩ := full_minor (M.map (Int.castRingHom K))
  let A : Matrix (Fin r) (Fin r) ℤ := M.submatrix x y
  have detK : (A.det : K) ≠ 0 := by simpa only [Int.cast_det] using nonzero
  have detZ : A.det ≠ 0 := fun h ↦ detK (by simp [h])
  have detF : ((A.map (Int.castRingHom F)).det) ≠ 0 := by
    have h : (A.det : F) ≠ 0 := by exact_mod_cast detZ
    simpa only [Int.cast_det] using h
  have full := Matrix.rank_of_isUnit (A.map (Int.castRingHom F))
    ((A.map (Int.castRingHom F)).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr detF))
  have le := submatrix_le (M.map (Int.castRingHom F)) x y
  change (A.map (Int.castRingHom F)).rank ≤ _ at le
  simpa only [full,Fintype.card_fin] using le

end LogRank.IntegerRankReduction
