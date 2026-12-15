import proofs.LogRank.SparseBasisZeroCorner
import proofs.LogRank.RankCutProtocol

/-! A sparse support pattern yields a dense rectangle of low local rank,
independently of the magnitudes of the entries or the field. -/

namespace LogRank.SparseBasisZeroCorner

open Finset Matrix BasisErrorPatterns RankCutProtocol

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [DecidableEq K]

/-- The half-column zero guarantee survives the rank drop, since the basis
mask selection only restricts the rows. -/
theorem support_rank_corner (M : Matrix X Y K) (s k a d : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (rank : M.rank≤s)
    (mean : d*(∑ x,∑ y,if M x y=0 then (0:ℕ) else 1) ≤ a*(Fintype.card X*Fintype.card Y))
    (budget : 8*a*s≤(k+1)*d) :
    ∃ L : Finset X,∃ G : Finset Y,Fintype.card X≤4*volume s k*L.card ∧ Fintype.card Y≤2*G.card ∧
      (sectionMatrix M L G).rank≤k ∧ ∀ x∈L,G.card≤2*(G.filter (fun y ↦ M x y=0)).card := by
  classical
  obtain ⟨H,G,hmass,gmass,thin,many⟩ := select_support_rows_cols M a d pos sparse mean
  let C := sectionMatrix M H G
  let A := C.transpose
  have rle : A.rank ≤ s := (Matrix.rank_transpose C).le.trans ((IntegerRankReduction.submatrix_le M ..).trans rank)
  obtain ⟨coord,spans⟩ := ProfileProtocol.spanning_rows A
  let e := (2*a*Fintype.card X)/d
  let E (j : Fin A.rank) := univ.filter (fun x : H ↦ M x.val (coord j).val≠0)
  have small (j : Fin A.rank) : (E j).card ≤ e := by
    let V := univ.filter (fun x ↦ M x (coord j).val≠0)
    let f (x : E j) : V := ⟨x.val.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.property).2⟩⟩
    have inject : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : V ↦ z.val) h))
    have low : (E j).card ≤ V.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inject
    exact low.trans (thin _ (coord j).property)
  have lim : 2*Fintype.card (Fin A.rank)*e≤(k+1)*Fintype.card H := by
    have floor : e*d≤2*a*Fintype.card X := Nat.div_mul_le_self ..
    have bound : 4*s*e≤(k+1)*Fintype.card X := by
      apply Nat.le_of_mul_le_mul_right (c:=d) _ pos
      calc
        4*s*e*d = 4*s*(e*d) := by ring
        _ ≤ 4*s*(2*a*Fintype.card X) := Nat.mul_le_mul_left _ floor
        _ = (8*a*s)*Fintype.card X := by ring
        _ ≤ ((k+1)*d)*Fintype.card X := Nat.mul_le_mul_right _ budget
        _ = _ := by ring
    have limH := bound.trans (Nat.mul_le_mul_left (k+1) hmass)
    rw [Fintype.card_fin,Fintype.card_coe]
    have rs := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 rle)
    nlinarith only [rs,limH]
  obtain ⟨_,D,P,kD,pmass,agree⟩ := select (fun _ : H ↦ ()) E e k 1 (by simp) small lim
  rw [Fintype.card_coe,Fintype.card_fin] at pmass
  let L := P.map (Function.Embedding.subtype _)
  have density : Fintype.card X≤4*volume s k*P.card := calc
    _ ≤ 2*H.card := hmass
    _ ≤ 2*(2*1*volume A.rank k*P.card) := Nat.mul_le_mul_left _ pmass
    _ ≤ 2*(2*1*volume s k*P.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (volume_mono rle k)))
    _ = _ := by ring
  refine ⟨L,G,by simpa only [L,card_map] using density,gmass,?_,?_⟩
  · have repr (x : L) : ∃ u∈P,u.val=x.val := by
      obtain ⟨u,hu,eqn⟩ := mem_map.mp x.property
      exact ⟨u,hu,eqn⟩
    choose origin belongs value using repr
    let proj : (H→K) →ₗ[K] (L→K) := LinearMap.funLeft K K origin
    let cols (j : D) := proj (A.row (coord j.val))
    let W := Submodule.span K (Set.range cols)
    have each (j : Fin A.rank) : A.row (coord j) ∈ W.comap proj := by
      change proj (A.row (coord j)) ∈ W
      by_cases h : j∈D
      · exact Submodule.subset_span ⟨(⟨j,h⟩ : D),rfl⟩
      · have vanishes : proj (A.row (coord j)) = 0 := by
          funext x
          change M (origin x).val (coord j).val=0
          by_cases h0 : M (origin x).val (coord j).val=0
          · exact h0
          · apply False.elim (h _)
            rw [← (agree _ (belongs x)).2,mem_mask]
            exact mem_filter.mpr ⟨mem_univ _,h0⟩
        rw [vanishes]
        exact W.zero_mem
    let B := sectionMatrix M L G
    have inW : Submodule.span K (Set.range B.transpose.row) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,rfl⟩
      have eqn : B.transpose.row y=proj (A.row y) := by
        funext x
        change M x.val y.val=M (origin x).val y.val
        rw [value]
      rw [eqn]
      exact spans (W.comap proj) each y
    calc
      B.rank = B.transpose.rank := B.rank_transpose.symm
      _ = Module.finrank K (Submodule.span K (Set.range B.transpose.row)) := B.transpose.rank_eq_finrank_span_row
      _ ≤ Module.finrank K W := Submodule.finrank_mono inW
      _ ≤ (Set.range cols).toFinset.card := finrank_span_le_card _
      _ ≤ D.card := by simpa only [Set.toFinset_card,Fintype.card_coe] using Fintype.card_range_le cols
      _ ≤ k := kD
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact many u.val u.property

end LogRank.SparseBasisZeroCorner
