import proofs.LogRank.LocalCubePeeling
import proofs.LogRank.HybridMassProtocol
import proofs.LogRank.HybridMomentWeight
import proofs.LogRank.MomentGrowthCore

/-! Slow growth at one product degree and strict rank loss of the dense
coefficient core can be used at different nodes of the same protocol. -/

namespace LogRank.MixedStructuralProtocol

open Finset Matrix UniversalCompletion RankCutProtocol MultiplicativeFoldProtocol
open LocalCubePeeling (Dictionary hard)
open AdaptiveMomentProtocol (slow)
open HigherSignMoments (raw)

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Row and column dictionaries whose common large-support core loses rank. -/
def loss (M : Matrix X Y ℤ) (k : ℕ) (P : Finset X) (Q : Finset Y) :=
  ∃ (B : Dictionary (sectionMatrix M P Q) (rk ℝ M P Q))
    (A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q)),
    rk ℝ M (hard A k) (hard B k) < rk ℝ M P Q

def terminal (r k c : ℕ) := max (max c (LocalCubePeeling.cost k r)) 3

def budget (r K L k c d : ℕ) := 4*((d+2*(L*(L+K*(L+1))*d))+terminal r k c+1)+1

/-- The choices of dictionary, degree, orientation and method may change
after every answer, even along one root-to-leaf path. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (K L k c d : ℕ) (positive : 0<K) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (data : ∀ P Q, let S := sectionMatrix (signMatrix M) P Q
      1<S.rank → Solves M P Q c ∨ loss M k P Q ∨ slow S K L ∨ slow S.transpose K L) :
    ∃ p : Protocol X Y,p.cost≤budget (M.map (Int.castRingHom ℝ)).rank K L k c d ∧
      ∀ x y,p.eval x y=M x y := by
  classical
  let r := (M.map (Int.castRingHom ℝ)).rank
  let b := terminal r k c
  let μ := HybridMomentWeight.weight M K L
  have cBound : c≤b := (Nat.le_max_left ..).trans (Nat.le_max_left ..)
  have sBound : LocalCubePeeling.cost k r≤b := (Nat.le_max_right ..).trans (Nat.le_max_left ..)
  have base : 3≤b := Nat.le_max_right ..
  apply HybridMassProtocol.protocol M μ b (d+2*(L*(L+K*(L+1))*d))
    (HybridMomentWeight.positive M K L)
  · intro P Q
    let S := sectionMatrix (signMatrix M) P Q
    by_cases high : 1<S.rank
    · rcases data P Q high with direct|sparse|growth
      · obtain ⟨p,depth,ok⟩ := direct
        exact Or.inl ⟨p,depth.trans cBound,ok⟩
      · obtain ⟨B,A,down⟩ := sparse
        have fall : μ (hard A k) (hard B k) < μ P Q :=
          HybridMomentWeight.strict M K L (LocalCubePeeling.hard_subset A k)
            (LocalCubePeeling.hard_subset B k) down
        obtain ⟨U,hU,V,hV,left,right,smaller⟩ := LocalCubePeeling.cut M binary P Q k B A
          (fun U V ↦ μ U V < μ P Q) fall
        exact Or.inr (Or.inl ⟨U,hU,V,hV,CentroidProtocol.restrict_works M left
          (Subset.refl _) (Subset.refl _) sBound,CentroidProtocol.restrict_works M right
          (Subset.refl _) (Subset.refl _) sBound,smaller⟩)
      · exact Or.inr (Or.inr (HybridMomentWeight.split M P Q K L positive high growth))
    · exact Or.inl (SignedRankTerminal.cheap M binary P Q b (by change S.rank+2≤b; omega))
  · exact HybridMomentWeight.root_cap M binary K L d top

/-- On the same expensive section, every tested degree grows on both
sides and every pair of rank-sized Boolean dictionaries has a full-rank
common core of large coefficient supports. -/
theorem obstruction (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (K L k c d : ℕ) (positive : 0<K) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (difficult : ¬ ∃ p : Protocol X Y,p.cost≤budget (M.map (Int.castRingHom ℝ)).rank K L k c d ∧
      ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X, ∃ Q : Finset Y, let S := sectionMatrix (signMatrix M) P Q
      1<S.rank ∧ ¬Solves M P Q c ∧
      (∀ i : Fin L, K*(raw S (i.val+1)).rank < (raw S (i.val+1+1)).rank ∧
        K*(raw S.transpose (i.val+1)).rank < (raw S.transpose (i.val+1+1)).rank) ∧
      ∀ (B : Dictionary (sectionMatrix M P Q) (rk ℝ M P Q))
        (A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q)),
        rk ℝ M (hard A k) (hard B k) = rk ℝ M P Q := by
  classical
  by_contra absent
  apply difficult
  apply protocol M binary K L k c d positive top
  intro P Q S hi
  by_contra! no
  obtain ⟨costly,thick,forward,backward⟩ := no
  apply absent
  refine ⟨P,Q,hi,costly,fun i ↦ ⟨lt_of_not_ge (fun z ↦ forward ⟨i,z⟩),
    lt_of_not_ge (fun z ↦ backward ⟨i,z⟩)⟩,fun B A ↦ ?_⟩
  apply le_antisymm (RankWidthDrop.rank_mono (M.map (Int.castRingHom ℝ))
    (LocalCubePeeling.hard_subset A k) (LocalCubePeeling.hard_subset B k))
  exact le_of_not_gt (fun drop ↦ thick ⟨B,A,drop⟩)

end
end LogRank.MixedStructuralProtocol
