import proofs.LogRank.HereditaryXorGrowth

/-! Express a binary row family in a basis chosen from its rows. The basis
rows become coordinate unit vectors, and all short-sum distinctions survive. -/

namespace LogRank.XorCoverProtocol

/-- Coordinates in a row basis preserve short-sum injectivity and ensure that
every standard unit vector occurs as an actual row. -/
theorem systematic_short_sum {I Q : Type*} [Fintype Q] (w : I → Row Q)
    (h : ℕ) (hw : ShortSumInjective w h) :
    ∃ q ≤ Fintype.card Q, ∃ v : I → (Fin q → Bit), ShortSumInjective v h ∧
      ∀ j : Fin q, ∃ i : I, ∀ k : Fin q, v i k = if k = j then 1 else 0 := by
  classical
  let U := Submodule.span Bit (Set.range w)
  let q := Module.finrank Bit U
  have qbound : q ≤ Fintype.card Q := U.finrank_le.trans_eq (Module.finrank_pi Bit)
  obtain ⟨f,hrows,hspan,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq Bit (Set.range w)
  let B := Basis.span hi
  let row (i : I) : Submodule.span Bit (Set.range f) :=
    ⟨w i, by rw [hspan]; exact Submodule.subset_span (Set.mem_range_self i)⟩
  let v (i : I) : Fin q → Bit := B.equivFun (row i)
  refine ⟨q,qbound,v,?_,?_⟩
  · intro A C hA hC eqn
    apply hw A C hA hC
    change (∑ i ∈ A, B.equivFun (row i)) = ∑ i ∈ C, B.equivFun (row i) at eqn
    rw [← map_sum, ← map_sum] at eqn
    have e := congrArg (fun x : Submodule.span Bit (Set.range f) ↦ x.val)
      (B.equivFun.injective eqn)
    simpa only [Submodule.coe_sum] using e
  · intro j
    obtain ⟨i,hei⟩ := hrows j
    have basis_row : row i = B j := Subtype.ext (hei.trans (Basis.span_apply hi j).symm)
    refine ⟨i,fun k ↦ ?_⟩
    change B.equivFun (row i) k = _
    rw [basis_row, B.equivFun_self]
    simp only [eq_comm]

end LogRank.XorCoverProtocol
