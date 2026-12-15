import proofs.LogRank.ArbitraryDeletionPath
import proofs.LogRank.PersistentMomentCore
import proofs.LogRank.MomentCodeDistance
import proofs.LogRank.ProductCodePatterns

/-! Product growth and minimum Hamming distance hold on the same
restriction, simultaneously in both input orientations. -/

namespace LogRank.PersistentProductCodes

open Matrix Finset RankCutProtocol MultiplicativeFoldProtocol UniversalCompletion
open ProductCodePatterns (Distance)
open HigherSignMoments (raw)

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
private theorem on_cols (A : Matrix X Y ℝ) (P : Finset X) (Q : Finset Y) (j m : ℕ)
    (ranks : ∀ (U : Finset Y),U⊆Q → (Q \ U).card≤m →
      (raw (sectionMatrix A P U) j).rank = (raw (sectionMatrix A P Q) j).rank) :
    Distance (sectionMatrix A P Q) j m := by
  classical
  intro v hv hne
  exact MomentCodeDistance.absolute_distance (raw (sectionMatrix A P Q) j) m
    (fun U sub h ↦ ranks U sub h) v hv hne

/-- Failure of the bounded-sequence protocol gives a section on which all
tested product codes have distance greater than T times two to the b−1.
The same section has fast dimension growth in both orientations. -/
theorem codes (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (K L b d T : ℕ) (pos : 0<K) (base : 3≤b) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (difficult : ¬∃ p : Protocol X Y,p.cost≤PersistentMomentCore.budget K L b d T ∧ ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X,∃ Q : Finset Y,let S := sectionMatrix (signMatrix M) P Q
      let m := T*2^(b-1)
      1<S.rank ∧ ¬Solves M P Q b ∧
      ∀ i : Fin L,let j := i.val+1
        K*(raw S j).rank<(raw S (j+1)).rank ∧
        K*(raw S.transpose j).rank<(raw S.transpose (j+1)).rank ∧
        Distance S j m ∧ Distance S (j+1) m ∧
        Distance S.transpose j m ∧ Distance S.transpose (j+1) m := by
  classical
  obtain ⟨P,Q,hi,hard,fast,remains⟩ := PersistentMomentCore.persistent M binary K L b d T pos base top difficult
  let A := signMatrix M
  let m := T*2^(b-1)
  have keep (U : Finset X) (V : Finset Y) (hp : U⊆P) (hq : V⊆Q)
      (low : (P \ U).card≤m) (small : (Q \ V).card≤m) :
      HybridWeightRigidity.SameSpectrum (sectionMatrix A U V) (sectionMatrix A P Q) L := by
    have path := ArbitraryDeletionPath.path M binary P Q U V (b-1) T b (by omega) hp hq low small
    exact (remains U V T le_rfl path).2.2
  have zeroP : (P \ P).card≤m := by simp
  have zeroQ : (Q \ Q).card≤m := by simp
  refine ⟨P,Q,hi,hard,fun i ↦ ⟨(fast i).1,(fast i).2,?_,?_,?_,?_⟩⟩
  · exact on_cols A P Q _ m (fun U sub small ↦ (keep P U (Subset.refl _) sub zeroP small i).1)
  · exact on_cols A P Q _ m (fun U sub small ↦ (keep P U (Subset.refl _) sub zeroP small i).2.1)
  · exact on_cols A.transpose Q P _ m (fun U sub small ↦ (keep U Q sub (Subset.refl _) small zeroQ i).2.2.1)
  · exact on_cols A.transpose Q P _ m (fun U sub small ↦ (keep U Q sub (Subset.refl _) small zeroQ i).2.2.2)

end LogRank.PersistentProductCodes
