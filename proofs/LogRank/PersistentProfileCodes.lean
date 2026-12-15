import proofs.LogRank.ProfileDeletionPath
import proofs.LogRank.PersistentProductCodes

/-! The distance and pattern conclusions count distinct full column profiles
on the witness, even when any of those profiles is represented repeatedly. -/

namespace LogRank.PersistentProfileCodes

open Finset Matrix Submodule UniversalCompletion RankCutProtocol MultiplicativeFoldProtocol
open HigherSignMoments (raw productSpace)
open ProfileDeletionPath (rowProfile colProfile)

noncomputable section

variable {X Y Z I : Type*}

/-- Number of distinct label classes met by a given set of indices. -/
def classes [DecidableEq I] (tag : Y → I) (F : Finset Y) : ℕ := (F.image tag).card

/-- Minimum support, counted by distinct labels under the specified mapping. -/
def Distance [Fintype Y] [DecidableEq I] (S : Matrix X Y ℝ) (tag : Y → I) (j m : ℕ) :=
  ∀ v ∈ productSpace S j,v ≠ 0 → m < classes tag (CubeSliceCount.support v)

private theorem on_cols [DecidableEq Y] [DecidableEq I] (A : Matrix X Y ℝ)
    (P : Finset X) (Q : Finset Y) (tag : Y → I) (j m : ℕ)
    (ranks : ∀ (U : Finset Y),U⊆Q → ((Q \ U).image tag).card≤m →
      (raw (sectionMatrix A P U) j).rank=(raw (sectionMatrix A P Q) j).rank) :
    Distance (sectionMatrix A P Q) (fun y : Q ↦ tag y.val) j m := by
  classical
  intro v mem nonzero
  by_contra! small
  let D := CubeSliceCount.support v
  let U := Q \ D.map (Function.Embedding.subtype _)
  have sub : U⊆Q := sdiff_subset
  have incl : (Q \ U).image tag ⊆ D.image (fun y : Q ↦ tag y.val) := by
    rintro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    have hit : y∈D.map (Function.Embedding.subtype _) := by
      by_contra miss
      exact (mem_sdiff.mp hy).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,miss⟩)
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hit
    exact mem_image_of_mem _ hz
  have sz : (D.image (fun y : Q ↦ tag y.val)).card ≤ m := small
  let f (y : U) : Q := ⟨y.val,sub y.property⟩
  have same : ((raw (sectionMatrix A P Q) j).submatrix id f).rank=(raw (sectionMatrix A P Q) j).rank :=
    ranks U sub ((card_le_card incl).trans sz)
  apply nonzero (MomentCodeDistance.vanish _ f same v mem ?_)
  intro y
  have absent : f y ∉ D := fun h ↦ (mem_sdiff.mp y.property).2 (mem_map.mpr ⟨f y,h,rfl⟩)
  simpa [D,CubeSliceCount.support] using absent

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Every nonzero tested product-code vector on the witness meets more than
T times two to the b−1 distinct full column profiles, or full row profiles
for the transpose. A profile includes the whole opposite side of the witness. -/
theorem codes (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (K L b d T : ℕ) (pos : 0<K) (base : 3≤b) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (difficult : ¬∃ p : Protocol X Y,p.cost≤PersistentMomentCore.budget K L b d T ∧ ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X,∃ Q : Finset Y,let S := sectionMatrix (signMatrix M) P Q
      let m := T*2^(b-1)
      let cols := fun y : Q ↦ colProfile M P y.val
      let rows := fun x : P ↦ rowProfile M Q x.val
      1<S.rank ∧ ¬Solves M P Q b ∧ ∀ i : Fin L,let j := i.val+1
        K*(raw S j).rank<(raw S (j+1)).rank ∧
        K*(raw S.transpose j).rank<(raw S.transpose (j+1)).rank ∧
        Distance S cols j m ∧ Distance S cols (j+1) m ∧
        Distance S.transpose rows j m ∧ Distance S.transpose rows (j+1) m := by
  classical
  obtain ⟨P,Q,hi,hard,fast,remains⟩ := PersistentMomentCore.persistent M binary K L b d T pos base top difficult
  let A := signMatrix M
  let m := T*2^(b-1)
  have keep (U : Finset X) (V : Finset Y) (hp : U⊆P) (hq : V⊆Q)
      (low : ((P \ U).image (rowProfile M Q)).card≤m)
      (small : ((Q \ V).image (colProfile M P)).card≤m) :
      HybridWeightRigidity.SameSpectrum (sectionMatrix A U V) (sectionMatrix A P Q) L := by
    have path := ProfileDeletionPath.path M binary P Q U V (b-1) T b (by omega) hp hq low small
    exact (remains U V T le_rfl path).2.2
  have zeroP : ((P \ P).image (rowProfile M Q)).card≤m := by simp
  have zeroQ : ((Q \ Q).image (colProfile M P)).card≤m := by simp
  refine ⟨P,Q,hi,hard,fun i ↦ ⟨(fast i).1,(fast i).2,?_,?_,?_,?_⟩⟩
  · exact on_cols A P Q _ _ m (fun U sub small ↦ (keep P U (Subset.refl _) sub zeroP small i).1)
  · exact on_cols A P Q _ _ m (fun U sub small ↦ (keep P U (Subset.refl _) sub zeroP small i).2.1)
  · exact on_cols A.transpose Q P _ _ m (fun U sub small ↦ (keep U Q sub (Subset.refl _) small zeroQ i).2.2.1)
  · exact on_cols A.transpose Q P _ _ m (fun U sub small ↦ (keep U Q sub (Subset.refl _) small zeroQ i).2.2.2)

/-- On such a code, repeated labels cannot account for a realized sequence
of pair-comparison answers: the count is by distinct complete profiles. -/
theorem pattern {U V J : Type*} [Fintype V] [DecidableEq J] (S : Matrix U V ℝ) (sg : ∀ x y,(S x y)^2=1)
    (tag : V → J) (j m : ℕ) (dist : Distance S tag j m) (a b : Fin j → U) (bits : Fin j → Bool) (w : V)
    (observed : ∀ i,decide (S (a i) w=S (b i) w)=bits i) :
    m < classes tag (univ.filter (fun y ↦ ∀ i,decide (S (a i) y=S (b i) y)=bits i)) :=
  ProductCodePatterns.measured_pattern S sg j m (classes tag) dist a b bits w observed

end
end LogRank.PersistentProfileCodes
