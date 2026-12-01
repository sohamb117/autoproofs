import proofs.LogRank.BatchMassProtocol
import proofs.LogRank.CoreTerminal
import proofs.LogRank.HybridWeightRigidity
import proofs.LogRank.MomentGrowthCore

/-! A hard matrix has a rapidly growing section whose ranks and terminal
hardness survive every bounded sequence of cheap row and column removals. -/

namespace LogRank.PersistentMomentCore

open Finset Matrix UniversalCompletion RankCutProtocol MultiplicativeFoldProtocol
open BatchMassProtocol (ExitPath Batch)
open HybridMomentWeight (weight)
open AdaptiveMomentProtocol (slow)
open HigherSignMoments (raw)

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def budget (K L b d T : ℕ) := 4*((d+2*(L*(L+K*(L+1))*d))+b+Nat.clog 2 (2*T+1))+1

/-- Every high sign-rank rectangle can finish, split at a low-growth
degree, or first remove up to T cheap pairs of slabs and reach a cheap
or strictly lower-weight rectangle. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (K L b d T : ℕ) (pos : 0<K) (base : 3≤b) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (data : ∀ P Q,let S := sectionMatrix (signMatrix M) P Q
      1<S.rank → Solves M P Q b ∨ Batch M (weight M K L) b T P Q ∨ slow S K L ∨ slow S.transpose K L) :
    ∃ p : Protocol X Y,p.cost≤budget K L b d T ∧ ∀ x y,p.eval x y=M x y := by
  classical
  apply BatchMassProtocol.protocol M (weight M K L) b T _ (HybridMomentWeight.positive M K L) _
    (HybridMomentWeight.root_cap M binary K L d top)
  intro P Q
  let S := sectionMatrix (signMatrix M) P Q
  by_cases high : 1<S.rank
  · rcases data P Q high with done|batch|growth
    · exact Or.inl done
    · exact Or.inr (Or.inl batch)
    · exact Or.inr (Or.inr (HybridMomentWeight.split M P Q K L pos high growth))
  · exact Or.inl (SignedRankTerminal.cheap M binary P Q b (by change S.rank+2≤b; omega))

/-- Every tested degree grows on one fixed section. Every endpoint of every
sequence of up to T arbitrary affordable slab removals retains its ordinary
rank, all its tested ranks in both orientations, and cost greater than b. -/
theorem persistent (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (K L b d T : ℕ) (pos : 0<K) (base : 3≤b) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (difficult : ¬∃ p : Protocol X Y,p.cost≤budget K L b d T ∧ ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X,∃ Q : Finset Y, let S := sectionMatrix (signMatrix M) P Q
      1<S.rank ∧ ¬Solves M P Q b ∧
      (∀ i : Fin L,K*(raw S (i.val+1)).rank<(raw S (i.val+1+1)).rank ∧
        K*(raw S.transpose (i.val+1)).rank<(raw S.transpose (i.val+1+1)).rank) ∧
      ∀ H U t,t≤T → ExitPath M b P Q H U t →
        ¬Solves M H U b ∧ rk ℝ M H U = rk ℝ M P Q ∧
          HybridWeightRigidity.SameSpectrum (sectionMatrix (signMatrix M) H U) S L := by
  classical
  by_contra absent
  apply difficult
  apply protocol M binary K L b d T pos base top
  intro P Q S high
  by_contra! no
  obtain ⟨expensive,stuck,forward,backward⟩ := no
  apply absent
  refine ⟨P,Q,high,expensive,fun i ↦ ⟨lt_of_not_ge (fun h ↦ forward ⟨i,h⟩),
    lt_of_not_ge (fun h ↦ backward ⟨i,h⟩)⟩,?_⟩
  intro H U t ht path
  have keep : ¬(weight M K L H U < weight M K L P Q ∨ Solves M H U b) :=
    fun exit ↦ stuck ⟨H,U,t,ht,path,exit⟩
  have hard : ¬Solves M H U b := fun yes ↦ keep (Or.inr yes)
  obtain ⟨rows,cols⟩ := path.subsets
  obtain ⟨hH,hU⟩ := CoreTerminal.nonempty M H U b hard
  have same := le_antisymm (HybridMomentWeight.mono M K L rows cols)
    (le_of_not_gt (fun drop ↦ keep (Or.inl drop)))
  exact ⟨hard,HybridWeightRigidity.equality M K L pos rows cols hH hU same⟩

end
end LogRank.PersistentMomentCore
