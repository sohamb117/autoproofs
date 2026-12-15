import proofs.LogRank.LineCubeFeatures

/-! Over every field a coordinate basis determines all selected rows.
On a line only the coordinates of this basis lying on the line can carry
information about its Boolean mask. -/

namespace LogRank.LineCubeSpan

open Matrix Submodule SpanOverlapCut RankCutProtocol

/-- Selected independent columns distinguish all rows distinguished by
the original matrix. -/
theorem information {S X K : Type*} [Fintype S] [Fintype X] [Field K]
    (M : Matrix S X K) : ∃ J : Finset X, J.card=M.rank ∧
      ∀ a b : S, (∀ x∈J,M a x=M b x) → M a=M b := by
  classical
  obtain ⟨v,mem,spans,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  choose idx hidx using mem
  have inject : Function.Injective idx := by
    intro i j h
    exact ind.injective (by rw [← hidx i,← hidx j,h])
  refine ⟨Finset.univ.image idx, ?_,?_⟩
  · rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_fin,M.rank_eq_finrank_span_cols]
  intro a b equal
  have known (i) : v i a=v i b := by
    rw [← hidx i]
    exact equal (idx i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  funext x
  have inc : M.col x ∈ span K (Set.range v) := by
    rw [spans]
    exact subset_span ⟨x,rfl⟩
  exact Submodule.span_induction (s:=Set.range v) (p:=fun y _ ↦ y a=y b)
    (fun _ ⟨i,h⟩ ↦ h ▸ known i) rfl
    (fun _ _ _ _ e f ↦ congrArg₂ (·+·) e f)
    (fun c _ _ e ↦ congrArg (c • ·) e) inc

/-- On every line the fiber of the selected row set fits into the Boolean
cube on its intersection with a common rank-size set of coordinates. -/
theorem fiber_bound {D U X K : Type*} [Fintype D] [Fintype U] [Fintype X]
    [DecidableEq D] [DecidableEq U] [DecidableEq X] [Field K]
    (e : D → U ↪ X) (P : Finset (D × (U → Bool))) :
    ∃ J : Finset X, J.card=rowRank (cube K e) P ∧ ∀ l : D,
      (P.filter (fun r ↦ r.1=l)).card ≤ 2^((J ∩ Finset.univ.map (e l)).card) := by
  classical
  let M := cube K e
  let A := M.submatrix (fun r : P ↦ r.val) id
  have rank : rowRank M P = A.rank :=
    A.rank_submatrix (Equiv.refl P) (allEquiv X)
  obtain ⟨J,size,determines⟩ := information A
  refine ⟨J,size.trans rank.symm,?_⟩
  intro l
  let W := J ∩ Finset.univ.map (e l)
  let code (r : D × (U → Bool)) : W → Bool := fun x ↦ decide (x.val∈points e r)
  let cell := P.filter (fun r ↦ r.1=l)
  have inject : Set.InjOn code (cell : Set (D × (U → Bool))) := by
    rintro ⟨i,b⟩ hb ⟨j,c⟩ hc eqn
    obtain ⟨rb,hi⟩ := Finset.mem_filter.mp hb
    obtain ⟨rc,hj⟩ := Finset.mem_filter.mp hc
    change i=l at hi
    change j=l at hj
    subst i
    subst j
    have full := determines ⟨(l,b),rb⟩ ⟨(l,c),rc⟩ (by
      intro x hx
      change cube K e (l,b) x=cube K e (l,c) x
      by_cases onLine : x ∈ Finset.univ.map (e l)
      · have bound := congrFun eqn (⟨x,Finset.mem_inter.mpr ⟨hx,onLine⟩⟩ : W)
        have same : x∈points e (l,b) ↔ x∈points e (l,c) := by simpa only [code,decide_eq_decide] using bound
        simp only [cube,same]
      · have out : x∉Set.range (e l) := by
          rintro ⟨u,rfl⟩
          exact onLine (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)
        rw [off_line K e l b x out,off_line K e l c x out])
    apply congrArg (Prod.mk l)
    funext u
    have atPoint := congrFun full (e l u)
    change cube K e (l,b) (e l u)=cube K e (l,c) (e l u) at atPoint
    rw [at_slot,at_slot] at atPoint
    cases hb' : b u <;> cases hc' : c u <;> simp_all
  have count := Finset.card_le_card_of_injOn (t:=Finset.univ) code (fun _ _ ↦ Finset.mem_univ _) inject
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at count
  exact count

/-- The common coordinate set also bounds the total population of a
family by the sum of the fiber bounds. -/
theorem cube_bound {D U X K : Type*} [Fintype D] [Fintype U] [Fintype X]
    [DecidableEq D] [DecidableEq U] [DecidableEq X] [Field K]
    (e : D → U ↪ X) (P : Finset (D × (U → Bool))) :
    ∃ J : Finset X, J.card=rowRank (cube K e) P ∧
      P.card ≤ ∑ l : D, 2^((J ∩ Finset.univ.map (e l)).card) := by
  obtain ⟨J,size,fibers⟩ := fiber_bound (K:=K) e P
  refine ⟨J,size,?_⟩
  have sum := Finset.card_eq_sum_card_fiberwise (s:=P) (t:=Finset.univ) (f:=Prod.fst)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [sum]
  exact Finset.sum_le_sum (fun l _ ↦ fibers l)

/-- Row-restricted version using the original point type for columns. -/
theorem cube_bound_submatrix {D U X K : Type*} [Fintype D] [Fintype U] [Fintype X]
    [DecidableEq D] [DecidableEq U] [DecidableEq X] [Field K]
    (e : D → U ↪ X) (P : Finset (D × (U → Bool))) :
    ∃ J : Finset X, J.card=((cube K e).submatrix (Subtype.val : P → _) id).rank ∧
      P.card ≤ ∑ l : D, 2^((J ∩ Finset.univ.map (e l)).card) := by
  let A := (cube K e).submatrix (Subtype.val : P → _) id
  have rank : rowRank (cube K e) P = A.rank := A.rank_submatrix (Equiv.refl P) (allEquiv X)
  obtain ⟨J,size,bound⟩ := cube_bound (K:=K) e P
  exact ⟨J,size.trans rank,bound⟩

end LogRank.LineCubeSpan
