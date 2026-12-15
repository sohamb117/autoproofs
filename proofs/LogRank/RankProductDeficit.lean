import proofs.LogRank.IntegerRankReduction

/-! A loss in the rank of a matrix product is bounded by the sum of the
two losses in its rectangular factors. -/

namespace LogRank.RankProductDeficit

open Matrix LinearMap Module Submodule

theorem product {X Y Z K : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Field K]
    (A : Matrix X Z K) (B : Matrix Z Y K) :
    A.rank+B.rank ≤ Fintype.card Z+(A*B).rank := by
  classical
  let f := A.mulVecLin
  let g := B.mulVecLin
  let S := LinearMap.range g
  let h := f.comp S.subtype
  have img : LinearMap.range h=LinearMap.range (f.comp g) := by
    simp only [h,LinearMap.range_comp,Submodule.range_subtype,S]
  have kin : (LinearMap.ker h).map S.subtype ≤ LinearMap.ker f := by
    rintro v ⟨x,hx,rfl⟩
    exact hx
  have kdim : finrank K (LinearMap.ker h) ≤ finrank K (LinearMap.ker f) := by
    rw [←Submodule.finrank_map_subtype_eq S (LinearMap.ker h)]
    exact Submodule.finrank_mono kin
  have hdim := LinearMap.finrank_range_add_finrank_ker h
  have fdim := LinearMap.finrank_range_add_finrank_ker f
  rw [img] at hdim
  rw [Module.finrank_fintype_fun_eq_card] at fdim
  have mult : (A*B).mulVecLin = f.comp g := Matrix.mulVecLin_mul A B
  change finrank K (LinearMap.range f)+finrank K S ≤ Fintype.card Z+finrank K (LinearMap.range (A*B).mulVecLin)
  rw [mult]
  omega

end LogRank.RankProductDeficit
