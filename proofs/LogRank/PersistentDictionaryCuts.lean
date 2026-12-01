import proofs.LogRank.PersistentMomentCore
import proofs.LogRank.SparseDictionaryBasis

/-! Sparse dictionary removals are valid for any choices of dictionaries.
Choosing actual bases removes at least the current rank of labels per side. -/

namespace LogRank.PersistentDictionaryCuts

open Finset Matrix RankCutProtocol MultiplicativeFoldProtocol
open LocalCubePeeling (Dictionary hard)
open BatchMassProtocol (ExitPath)

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
/-- Join adjacent sequences of affordable removals. -/
theorem append {M : Matrix X Y ℤ} {b t n : ℕ}
    {P H A : Finset X} {Q U B : Finset Y}
    (first : ExitPath M b P Q H U t) (last : ExitPath M b H U A B n) :
    ExitPath M b P Q A B (t+n) := by
  induction first with
  | done _ _ => simpa only [Nat.zero_add] using last
  | cut hr hc rows cols _ ih =>
    simpa only [Nat.succ_add] using ExitPath.cut hr hc rows cols (ih last)

/-- An arbitrary pair of rank-sized Boolean dictionaries gives an admissible
one-step removal when its naming bound fits the terminal budget. -/
theorem single (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (k b : ℕ)
    (price : LocalCubePeeling.cost k (M.map (Int.castRingHom ℝ)).rank ≤ b)
    (B : Dictionary (sectionMatrix M P Q) (rk ℝ M P Q))
    (A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q)) :
    ExitPath M b P Q (hard A k) (hard B k) 1 := by
  classical
  obtain ⟨U,hU,V,hV,left,right,eU,eV⟩ := LocalCubePeeling.cut M binary P Q k B A
    (fun U V ↦ U=hard A k ∧ V=hard B k) ⟨rfl,rfl⟩
  subst U
  subst V
  exact ExitPath.cut hU hV (CentroidProtocol.restrict_works M left (Subset.refl _) (Subset.refl _) price)
    (CentroidProtocol.restrict_works M right (Subset.refl _) (Subset.refl _) price) (ExitPath.done ..)

/-- A rank-preserving section of rank q admits T successive eliminations of
actual bases and retains rank q at the end. Each round removes at least q
distinct row labels and q distinct column labels. -/
theorem basis_rounds (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (k b T : ℕ) (positive : 1≤k)
    (price : LocalCubePeeling.cost k (M.map (Int.castRingHom ℝ)).rank ≤ b)
    (stable : ∀ U V t,t≤T → ExitPath M b P Q U V t → rk ℝ M U V = rk ℝ M P Q) :
    ∃ U V, ExitPath M b P Q U V T ∧ rk ℝ M U V=rk ℝ M P Q ∧
      U.card+T*rk ℝ M P Q ≤ P.card ∧ V.card+T*rk ℝ M P Q ≤ Q.card := by
  classical
  let q := rk ℝ M P Q
  have go (t : ℕ) (ht : t≤T) : ∃ U V,ExitPath M b P Q U V t ∧
      U.card+t*q ≤ P.card ∧ V.card+t*q ≤ Q.card := by
    induction t with
    | zero => exact ⟨P,Q,ExitPath.done P Q,by simp,by simp⟩
    | succ t ih =>
      obtain ⟨U,V,path,rows,cols⟩ := ih (by omega)
      have same : rk ℝ M U V=q := stable U V t (by omega) path
      obtain ⟨B,A,_,_,cutcols,cutrows⟩ := SparseDictionaryBasis.two_sided M binary U V k positive
      refine ⟨hard A k,hard B k,append path (single M binary U V k b price B A),?_,?_⟩
      · rw [Nat.succ_mul]
        omega
      · rw [Nat.succ_mul]
        omega
  obtain ⟨U,V,path,rows,cols⟩ := go T le_rfl
  exact ⟨U,V,path,stable U V T le_rfl path,rows,cols⟩

/-- Including the rank still present after the last round yields the minimum
number of distinct row and column labels in this persistent section. -/
theorem label_count (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (k b T : ℕ) (positive : 1≤k)
    (price : LocalCubePeeling.cost k (M.map (Int.castRingHom ℝ)).rank ≤ b)
    (stable : ∀ U V t,t≤T → ExitPath M b P Q U V t → rk ℝ M U V = rk ℝ M P Q) :
    (T+1)*rk ℝ M P Q ≤ P.card ∧ (T+1)*rk ℝ M P Q ≤ Q.card := by
  obtain ⟨U,V,_,same,rows,cols⟩ := basis_rounds M binary P Q k b T positive price stable
  let C := sectionMatrix (M.map (Int.castRingHom ℝ)) U V
  have hU : rk ℝ M U V ≤ U.card := by simpa only [Fintype.card_coe] using C.rank_le_card_height
  have hV : rk ℝ M U V ≤ V.card := by simpa only [Fintype.card_coe] using C.rank_le_card_width
  rw [same] at hU hV
  rw [Nat.succ_mul]
  omega

end
end LogRank.PersistentDictionaryCuts
