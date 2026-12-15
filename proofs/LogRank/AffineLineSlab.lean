import proofs.LogRank.AffineLineMatrix

/-! All masks on a set of parallel affine lines give an all-column slab
whose rank is at most the number of covered points, over every field. -/

namespace LogRank.AffineLineSlab

open Matrix Submodule AffineLineMatrix RankCutProtocol

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def put (D : Finset F) (s : F) (hs : s∈D) (H : Finset F) :
    (H × (F → Bool)) ↪ Word F (bySlopes D) where
  toFun v := (⟨(s,v.1.val),(mem_bySlopes D _).mpr hs⟩,v.2)
  inj' := by
    intro a b e
    exact Prod.ext (Subtype.ext (congrArg (fun w : Word F (bySlopes D) ↦ w.1.val.2) e)) (congrArg (fun w : Word F (bySlopes D) ↦ w.2) e)

/-- Select every mask on the lines of slope s with intercept in H. -/
def slab (D : Finset F) (s : F) (hs : s∈D) (H : Finset F) : Finset (Word F (bySlopes D)) :=
  Finset.univ.map (put D s hs H)

omit [Field F] in
theorem slab_card (D : Finset F) (s : F) (hs : s∈D) (H : Finset F) :
    (slab D s hs H).card=H.card*2^(Fintype.card F) := by
  simp only [slab,Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool]

omit [Field F] in
theorem word_card (D : Finset F) : Fintype.card (Word F (bySlopes D))=D.card*Fintype.card F*2^(Fintype.card F) := by
  simp only [Word,Fintype.card_prod,Fintype.card_coe,bySlopes_card,Fintype.card_fun,Fintype.card_bool]

private theorem intercept (D : Finset F) (s : F) (hs : s∈D) (H : Finset F) (r : Word F (bySlopes D))
    (inSlab : r∈slab D s hs H) {x : Point F} (chosen : x∈selected (bySlopes D) r) :
    x.2-s*x.1∈H := by
  obtain ⟨⟨h,b⟩,_,rfl⟩ := Finset.mem_map.mp inSlab
  have eqn := (mem_support ..).mp (selected_subset _ _ chosen)
  change x.2=s*x.1+h.val at eqn
  rw [eqn,add_sub_cancel_left]
  exact h.property

/-- Arbitrary further restrictions of the columns are allowed. -/
theorem rank_le (K : Type*) [Field K] (D : Finset F) (B : Finset (Line F))
    (s : F) (hs : s∈D) (H : Finset F) (Q : Finset (Word F B)) :
    (sectionMatrix ((matrix (bySlopes D) B).map (Int.castRingHom K)) (slab D s hs H) Q).rank ≤
      Fintype.card F*H.card := by
  classical
  let P := slab D s hs H
  let A := (feature K (bySlopes D)).submatrix (Subtype.val : P→_) id
  let cols (v : F × H) := A.col (v.1,s*v.1+v.2.val)
  have bound : Submodule.span K (Set.range A.col) ≤ Submodule.span K (Set.range cols) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    by_cases loc : x.2-s*x.1∈H
    · apply Submodule.subset_span
      refine ⟨(x.1,⟨x.2-s*x.1,loc⟩),?_⟩
      apply congrArg A.col
      exact Prod.ext rfl (by dsimp; ring)
    · have zero : A.col x=0 := by
        funext r
        have out : x∉selected (bySlopes D) r.val := fun h ↦ loc (intercept D s hs H r.val r.property h)
        change (if x∈selected (bySlopes D) r.val then (1:K) else 0)=0
        simp [out]
      exact zero ▸ Submodule.zero_mem _
  have dim : A.rank≤Fintype.card F*H.card := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono bound).trans (by simpa only [Fintype.card_prod,Fintype.card_coe] using finrank_range_le_card cols)
  rw [section_eq]
  exact (Matrix.rank_mul_le_left ..).trans dim

/-- Keeping half of one parallel class costs at most a factor three
times the number of available slopes in row density. -/
theorem density (D : Finset F) (s : F) (hs : s∈D) (H : Finset F)
    (half : H.card=Fintype.card F/2) :
    Fintype.card (Word F (bySlopes D)) ≤ (3*D.card)*(slab D s hs H).card := by
  have size : 2≤Fintype.card F := Fintype.one_lt_card
  have floor : Fintype.card F ≤ 3*H.card := by omega
  rw [word_card,slab_card]
  calc
    _ ≤ D.card*(3*H.card)*2^(Fintype.card F) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ floor)
    _ = _ := by ring

universe u

/-- One chosen slab works simultaneously over every scalar field. -/
theorem half_slab (D : Finset F) (nonempty : D.Nonempty) (B : Finset (Line F)) :
    ∃ P : Finset (Word F (bySlopes D)),
      Fintype.card (Word F (bySlopes D)) ≤ (3*D.card)*P.card ∧
        ∀ (K : Type u) [Field K] (Q : Finset (Word F B)),
          (sectionMatrix ((matrix (bySlopes D) B).map (Int.castRingHom K)) P Q).rank ≤
            Fintype.card F*(Fintype.card F/2) := by
  obtain ⟨s,hs⟩ := nonempty
  obtain ⟨H,_,size⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset F)) (n:=Fintype.card F/2)
    (by rw [Finset.card_univ]; exact Nat.div_le_self ..)
  exact ⟨slab D s hs H,density D s hs H size,fun K _ Q ↦ (rank_le K D B s hs H Q).trans_eq (congrArg (Fintype.card F*·) size)⟩

end LogRank.AffineLineSlab
