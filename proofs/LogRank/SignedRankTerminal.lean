import proofs.LogRank.MultiplicativeFoldProtocol
import Mathlib.Tactic

/-! Small signed rank gives a direct protocol on a rectangle. -/

namespace LogRank.SignedRankTerminal

open Finset Matrix RankCutProtocol UniversalCompletion MultiplicativeFoldProtocol

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem raw_le (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    (M.map (Int.castRingHom ℝ)).rank≤(signMatrix M).rank+1 := by
  classical
  let A := M.map (Int.castRingHom ℝ)
  let S := signMatrix M
  let U := Submodule.span ℝ (Set.range S.row)
  let ones : Y→ℝ := 1
  let V := Submodule.span ℝ ({ones} : Set (Y→ℝ))
  have span : Submodule.span ℝ (Set.range A.row)≤U⊔V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have form : A.row x=(-1/2:ℝ) • S.row x+(1/2:ℝ) • ones := by
      funext y
      rcases binary x y with h|h <;> norm_num [A,S,ones,signMatrix,XorCoverProtocol.signs,
        XorCoverProtocol.phase,XorCoverProtocol.rowBits,Matrix.row_apply,h]
    rw [form]
    exact Submodule.add_mem_sup (U.smul_mem _ (Submodule.subset_span ⟨x,rfl⟩))
      (V.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  have one : Module.finrank ℝ V≤1 := by
    by_cases zero : ones=0
    · change Module.finrank ℝ (Submodule.span ℝ ({ones} : Set (Y→ℝ)))≤1
      rw [zero,Submodule.span_zero_singleton,finrank_bot]
      decide
    · exact (finrank_span_singleton zero).le
  change A.rank≤S.rank+1
  rw [A.rank_eq_finrank_span_row,S.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono span).trans ((Submodule.finrank_add_le_finrank_add_finrank U V).trans
    (Nat.add_le_add_left one _))

omit [Fintype X] [Fintype Y] in
theorem ambient (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (c : ℕ) (works : Works M P Q c) :
    Solves M P Q c := by
  classical
  by_cases hasRows : P.Nonempty
  · by_cases hasCols : Q.Nonempty
    · obtain ⟨p,cost,ok⟩ := works
      let f (x:X) : P := if hx:x∈P then ⟨x,hx⟩ else ⟨hasRows.choose,hasRows.choose_spec⟩
      let g (y:Y) : Q := if hy:y∈Q then ⟨y,hy⟩ else ⟨hasCols.choose,hasCols.choose_spec⟩
      refine ⟨p.restrict f g,by simpa only [Protocol.cost_restrict] using cost,?_⟩
      intro x hx y hy
      simpa only [Protocol.eval_restrict,f,g,dif_pos hx,dif_pos hy,sectionMatrix,Matrix.submatrix_apply] using
        ((Protocol.eval_restrict f g p x y).trans (ok (f x) (g y)))
    · exact ⟨.leaf 0,Nat.zero_le _,fun _ _ y hy ↦ (hasCols ⟨y,hy⟩).elim⟩
  · exact ⟨.leaf 0,Nat.zero_le _,fun x hx ↦ (hasRows ⟨x,hx⟩).elim⟩

omit [Fintype X] [Fintype Y] in
theorem cheap (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (P : Finset X) (Q : Finset Y)
    (c : ℕ) (rank : (sectionMatrix (signMatrix M) P Q).rank+2≤c) : Solves M P Q c := by
  classical
  apply ambient M P Q c
  apply RankCutProtocol.cheap ℝ M binary P Q c
  have bound := raw_le (sectionMatrix M P Q) (fun x y ↦ binary x.val y.val)
  change rk ℝ M P Q≤(sectionMatrix (signMatrix M) P Q).rank+1 at bound
  omega

end LogRank.SignedRankTerminal
