import proofs.LogRank.QuadraticColumnProtocol
import proofs.LogRank.RankOverlapBudget
import proofs.LogRank.SignedRankTerminal

/-! On a hard rectangle, one coordinate of one column basis can suffice.
The column holder reports whether that coefficient vanishes. The zero
branch lies in a hyperplane. The other lies in an incident relation space
with one additional dimension. Either player may supply the basis. -/

namespace LogRank.QuadraticPivotProtocol

open Matrix Finset Submodule UniversalCompletion MultiplicativeFoldProtocol RankCutProtocol
open QuadraticCoefficientSpace

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A single coordinate of a spanning family of signed columns whose size
is tight for matrix rank. Only its own incident space must be small. -/
def Certificate (S : Matrix X Y ℝ) (w : ℕ) : Prop :=
  ∃ (f : Fin S.rank → Y) (i : Fin S.rank),
    (∀ y, S.col y ∈ LinearMap.range (eval (fun j ↦ S.col (f j)))) ∧
      Module.finrank ℝ (localRelations (fun j ↦ S.col (f j)) i)≤w

omit [Fintype Y] in
/-- Rank of a column restriction whose columns lie in one subspace. -/
private theorem rank_le_of_mem {U : Type*} [Fintype U] (S : Matrix X Y ℝ) (g : U→Y)
    (V : Submodule ℝ (X→ℝ)) (inside : ∀ u,S.col (g u)∈V) :
    (S.submatrix id g).rank≤Module.finrank ℝ V := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  exact inside u

/-- The negative answer strictly lowers rank even when the incident relation
space has large dimension. The positive answer has rank at most w+1. -/
theorem branches (S : Matrix X Y ℝ) (square : ∀ x y,(S x y)^2=1) (w : ℕ)
    (cert : Certificate S w) :
    ∃ tag : Y→Bool,∀ (U : Type u) [Fintype U] (g : U→Y),
      ((∀ z,tag (g z)=false) → (S.submatrix id g).rank<S.rank) ∧
      ((∀ z,tag (g z)=true) → (S.submatrix id g).rank≤w+1) := by
  classical
  obtain ⟨f,i,spans,small⟩ := cert
  let C (j : Fin S.rank) := S.col (f j)
  change Module.finrank ℝ (localRelations C i)≤w at small
  choose a ha using spans
  let tag (y : Y) := decide (a y i≠0)
  let p : (Fin S.rank→ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have proper : LinearMap.ker p < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eqn
    have h : (Pi.single i 1 : Fin S.rank→ℝ)∈LinearMap.ker p := by rw [eqn]; trivial
    change (Pi.single i 1 : Fin S.rank→ℝ) i=0 at h
    simp at h
  have dim : Module.finrank ℝ (LinearMap.ker p)<S.rank := by
    simpa only [finrank_top,Module.finrank_pi,Fintype.card_fin] using Submodule.finrank_lt_finrank_of_lt proper
  refine ⟨tag,?_⟩
  intro U _ g
  constructor
  · intro zero
    apply lt_of_le_of_lt (rank_le_of_mem S g ((LinearMap.ker p).map (eval C)) ?_)
      ((Submodule.finrank_map_le _ _).trans_lt dim)
    intro z
    refine ⟨a (g z),?_,ha (g z)⟩
    change a (g z) i=0
    simpa [tag] using zero z
  · intro nz
    apply (rank_le_of_mem S g ((pivotSpace C i).map (eval C)) ?_).trans
      ((Submodule.finrank_map_le _ _).trans ((finrank_pivot_le C i).trans (by omega)))
    intro z
    refine ⟨a (g z),coefficient_mem C (a (g z)) (fun j x ↦ square x (f j)) ?_ i ?_,ha (g z)⟩
    · intro x
      change ((eval (fun j ↦ S.col (f j)) (a (g z))) x)^2=1
      rw [ha]
      exact square x (g z)
    · simpa [tag] using nz z

omit [Fintype X] [Fintype Y] in
theorem col (A : Matrix X Y ℝ) (square : ∀ x y,(A x y)^2=1) (P : Finset X) (Q : Finset Y)
    (w : ℕ) (hard : w+1<(sectionMatrix A P Q).rank) (cert : Certificate (sectionMatrix A P Q) w) :
    RankMassProtocol.ColSlack (fun L R ↦ (sectionMatrix A L R).rank) w P Q := by
  classical
  let S := sectionMatrix A P Q
  obtain ⟨t,children⟩ := branches S (fun x y ↦ square x.val y.val) w cert
  let tag (y : Y) := if h:y∈Q then t ⟨y,h⟩ else false
  let R (b : Bool) := MultiplicativeFoldProtocol.side Q tag b
  let g (b : Bool) (y:R b) : Q := ⟨y.val,(mem_filter.mp y.property).1⟩
  have consistent (b : Bool) (y : R b) : t (g b y)=b := by
    simpa only [tag,dif_pos (mem_filter.mp y.property).1,g] using (mem_filter.mp y.property).2
  have zero : (sectionMatrix A P (R false)).rank<S.rank := (children _ (g false)).1 (consistent false)
  have nz : (sectionMatrix A P (R true)).rank≤w+1 := (children _ (g true)).2 (consistent true)
  change w+1<S.rank at hard
  refine ⟨tag,?_,?_⟩
  · intro b
    cases b
    · exact zero
    · exact nz.trans_lt hard
  · change (sectionMatrix A P (R false)).rank+(sectionMatrix A P (R true)).rank≤S.rank+w
    omega

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w d c : ℕ)
    (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),w+1<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ Certificate (sectionMatrix (signMatrix M) P Q) w ∨
        Certificate (sectionMatrix (signMatrix M) P Q).transpose w) :
    ∃ p : Protocol X Y,p.cost≤4*(d+max c (w+3))+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let ρ (P : Finset X) (Q : Finset Y) := (sectionMatrix A P Q).rank
  have square (x : X) (y : Y) : (A x y)^2=1 := QuadraticColumnProtocol.entry_square M x y
  apply RankMassProtocol.of_slack M ρ w (max c (w+3)) d
  · intro P Q low
    apply SignedRankTerminal.cheap M binary P Q
    change (sectionMatrix A P Q).rank≤w+1 at low
    exact (Nat.add_le_add_right low 2).trans (Nat.le_max_right ..)
  · intro P Q hard
    rcases localData P Q hard with done|cols|rows
    · obtain ⟨p,cost,ok⟩ := done
      exact Or.inl ⟨p,cost.trans (Nat.le_max_left ..),ok⟩
    · exact Or.inr (Or.inr (col A square P Q w hard cols))
    · have hard' : w+1<(sectionMatrix A.transpose Q P).rank := by
        change w+1<(sectionMatrix A P Q).transpose.rank
        simpa only [Matrix.rank_transpose] using hard
      obtain ⟨tag,down,add⟩ := col A.transpose (fun y x ↦ square x y) Q P w hard' rows
      refine Or.inr (Or.inl ⟨tag,?_,?_⟩)
      · intro b
        have h := down b
        change (sectionMatrix A (MultiplicativeFoldProtocol.side P tag b) Q).transpose.rank<
          (sectionMatrix A P Q).transpose.rank at h
        simpa only [Matrix.rank_transpose] using h
      · change (sectionMatrix A (MultiplicativeFoldProtocol.side P tag false) Q).transpose.rank+
            (sectionMatrix A (MultiplicativeFoldProtocol.side P tag true) Q).transpose.rank≤
            (sectionMatrix A P Q).transpose.rank+w at add
        simpa only [Matrix.rank_transpose] using add
  · apply max_le Nat.one_le_two_pow
    exact (Nat.sub_le ..).trans ((IntegerRankReduction.submatrix_le A _ _).trans ((sign_rank M binary).trans top))

end LogRank.QuadraticPivotProtocol
