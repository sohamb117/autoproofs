import proofs.LogRank.AdaptiveMomentProtocol
import proofs.LogRank.RankWidthDrop

/-! Ordinary real rank and adaptive product ranks can be used in the same
potential. A strict ordinary rank drop spends potential, and a slow
moment level supplies a one-bit split whose children share the budget. -/

namespace LogRank.HybridMomentWeight

open Matrix Finset AdaptiveMomentProtocol
open RankCutProtocol (rk sectionMatrix)
open MultiplicativeFoldProtocol (signMatrix sign_rank side)

variable {X Y : Type*}

/-- Weight of a rectangle, including those with rank zero. -/
noncomputable def weight (M : Matrix X Y ℤ) (K L : ℕ) (P : Finset X) (Q : Finset Y) : ℕ :=
  mass (sectionMatrix (signMatrix M) P Q) K L * (rk ℝ M P Q + 1)

theorem positive (M : Matrix X Y ℤ) (K L : ℕ) (P : Finset X) (Q : Finset Y) :
    0 < weight M K L P Q :=
  Nat.mul_pos (mass_pos ..) (Nat.succ_pos _)

private theorem mass_nested (M : Matrix X Y ℤ) (K L : ℕ)
    {P P' : Finset X} {Q Q' : Finset Y} (rows : P' ⊆ P) (cols : Q' ⊆ Q) :
    mass (sectionMatrix (signMatrix M) P' Q') K L ≤ mass (sectionMatrix (signMatrix M) P Q) K L :=
  mass_mono (sectionMatrix (signMatrix M) P Q)
    (fun x : P' ↦ (⟨x.val,rows x.property⟩ : P)) (fun y : Q' ↦ (⟨y.val,cols y.property⟩ : Q)) K L

theorem mono (M : Matrix X Y ℤ) (K L : ℕ) {P P' : Finset X} {Q Q' : Finset Y}
    (rows : P' ⊆ P) (cols : Q' ⊆ Q) : weight M K L P' Q' ≤ weight M K L P Q :=
  Nat.mul_le_mul (mass_nested M K L rows cols)
    (Nat.succ_le_succ (RankWidthDrop.rank_mono (M.map (Int.castRingHom ℝ)) rows cols))

theorem strict (M : Matrix X Y ℤ) (K L : ℕ) {P P' : Finset X} {Q Q' : Finset Y}
    (rows : P' ⊆ P) (cols : Q' ⊆ Q) (drop : rk ℝ M P' Q' < rk ℝ M P Q) :
    weight M K L P' Q' < weight M K L P Q :=
  (Nat.mul_le_mul_right _ (mass_nested M K L rows cols)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ drop) (mass_pos ..))

theorem root_cap [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y = 0 ∨ M x y = 1) (K L d : ℕ)
    (top : (M.map (Int.castRingHom ℝ)).rank + 1 ≤ 2^d) :
    weight M K L univ univ ≤ 2^(d + 2*(L*(L+K*(L+1))*d)) := by
  let S := sectionMatrix (signMatrix M) univ univ
  have signed : S.rank ≤ 2^d := (IntegerRankReduction.submatrix_le (signMatrix M) _ _).trans
    ((sign_rank M binary).trans top)
  have ordinary : rk ℝ M univ univ + 1 ≤ 2^d :=
    (Nat.succ_le_succ (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) _ _)).trans top
  exact (Nat.mul_le_mul (mass_cap S K L d signed) ordinary).trans_eq (by rw [←pow_add, Nat.add_comm])

theorem split (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y)
    (K L : ℕ) (pos : 0 < K) (hard : 1 < (sectionMatrix (signMatrix M) P Q).rank)
    (cert : slow (sectionMatrix (signMatrix M) P Q) K L ∨
      slow (sectionMatrix (signMatrix M) P Q).transpose K L) :
    RankMassProtocol.Row (weight M K L) P Q ∨ RankMassProtocol.Col (weight M K L) P Q := by
  have sg (x : X) (y : Y) : ((signMatrix M) x y)^2 = 1 := QuadraticColumnProtocol.entry_square M x y
  have rank_factor {P' : Finset X} {Q' : Finset Y} (hp : P' ⊆ P) (hq : Q' ⊆ Q) :
      rk ℝ M P' Q' + 1 ≤ rk ℝ M P Q + 1 :=
    Nat.succ_le_succ (RankWidthDrop.rank_mono (M.map (Int.castRingHom ℝ)) hp hq)
  rcases cert with cols | rows
  · obtain ⟨tag,cut⟩ := column (signMatrix M) sg P Q K L pos hard cols
    refine Or.inr ⟨tag,?_⟩
    exact MomentMenuBudget.weighted _ _ _ _ _ _ cut
      (rank_factor (Subset.refl _) (filter_subset ..)) (rank_factor (Subset.refl _) (filter_subset ..))
  · obtain ⟨tag,cut⟩ := row (signMatrix M) sg P Q K L pos hard rows
    refine Or.inl ⟨tag,?_⟩
    exact MomentMenuBudget.weighted _ _ _ _ _ _ cut
      (rank_factor (filter_subset ..) (Subset.refl _)) (rank_factor (filter_subset ..) (Subset.refl _))

end LogRank.HybridMomentWeight
