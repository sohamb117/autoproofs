import proofs.LogRank.RankOverlapBudget
import proofs.LogRank.SignedRankTerminal
import proofs.LogRank.MomentRatioStructure
import proofs.LogRank.MomentRatioBudget

/-! Each hard restriction may choose whichever orientation has row-product
rank at most K times its sign rank. A query of two row signs pays for both
child potentials even when the next query is supplied by the other side. -/

namespace LogRank.MomentRatioProtocol

open Finset Matrix MultiplicativeFoldProtocol RankCutProtocol UniversalCompletion
open BilinearSignDimension MomentQueryDescent MomentRatioStructure

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def mass (S : Matrix X Y ℝ) (K : ℕ) :=
  max 1 (S.rank*(moments S).rank^K*(moments S.transpose).rank^K)

theorem mass_swap (S : Matrix X Y ℝ) (K : ℕ) : mass S.transpose K=mass S K := by
  unfold mass
  rw [Matrix.rank_transpose,Matrix.transpose_transpose]
  ring_nf

private theorem mass_eq [Nonempty X] [Nonempty Y] (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (K : ℕ) :
    mass S K = S.rank*(moments S).rank^K*(moments S.transpose).rank^K := by
  apply max_eq_right
  have l := MomentRatioStructure.positive S sg
  have u := MomentRatioStructure.positive (moments S) (moment_sign S sg)
  have v := MomentRatioStructure.positive (moments S.transpose) (moment_sign S.transpose (fun y x ↦ sg x y))
  exact Nat.mul_pos (Nat.mul_pos l (pow_pos u K)) (pow_pos v K)

omit [Fintype X] [Fintype Y] in
/-- The loss inequality for the chosen product rank pays both children. The
other product rank is monotone and hence can be retained in the same mass. -/
theorem col_step (A : Matrix X Y ℝ) (sg : ∀ x y,(A x y)^2=1) (P : Finset X) (Q : Finset Y)
    (K : ℕ) (pos : 0<K) (hard : 1<(sectionMatrix A P Q).rank)
    (ratio : (moments (sectionMatrix A P Q)).rank≤K*(sectionMatrix A P Q).rank) :
    RankMassProtocol.Col (fun L T ↦ mass (sectionMatrix A L T) K) P Q := by
  classical
  let S := sectionMatrix A P Q
  have sgn (x : P) (y : Q) : (S x y)^2=1 := sg x.val y.val
  obtain ⟨a,i,witness⟩ := informative S sgn hard
  let t := disagreement S a i
  let tag (y : Y) := if h:y∈Q then t ⟨y,h⟩ else false
  let R (b : Bool) := MultiplicativeFoldProtocol.side Q tag b
  let g (b : Bool) (y : R b) : Q := ⟨y.val,(mem_filter.mp y.property).1⟩
  let N (b : Bool) : Matrix P (R b) ℝ := S.submatrix id (g b)
  have localTag (b : Bool) (y : R b) : t (g b y)=b := by
    simpa only [tag,dif_pos (mem_filter.mp y.property).1,g] using (mem_filter.mp y.property).2
  have child_eq (b : Bool) : mass (N b) K=(N b).rank*(moments (N b)).rank^K*(moments (N b).transpose).rank^K := by
    obtain ⟨y,hy⟩ := witness b
    letI : Nonempty P := ⟨a⟩
    letI : Nonempty (R b) := ⟨⟨y.val,mem_filter.mpr ⟨y.property,by simpa only [tag,dif_pos y.property] using hy⟩⟩⟩
    exact mass_eq (N b) (fun x z ↦ sgn x (g b z)) K
  have rank_le (b : Bool) : (N b).rank≤S.rank := IntegerRankReduction.submatrix_le S id (g b)
  have other (b : Bool) : (moments (N b).transpose).rank≤(moments S.transpose).rank := moment_mono S.transpose (g b) id
  have odd (b : Bool) : (moments (N b)).rank+(N (!b)).rank≤(moments S).rank :=
    quadratic_query S sgn a i b (g b) (g (!b)) (localTag b) (localTag (!b))
  have bound := MomentRatioBudget.budget K S.rank (moments S).rank (N false).rank (N true).rank
    (moments (N false)).rank (moments (N true)).rank pos (by change 1<S.rank at hard; omega)
    (rank_le false) (rank_le true) (odd false) (odd true) ratio
  refine ⟨tag,?_⟩
  change mass (N false) K+mass (N true) K≤mass S K
  rw [child_eq,child_eq]
  apply le_trans _ (le_max_right ..)
  calc
    _ ≤ (N false).rank*(moments (N false)).rank^K*(moments S.transpose).rank^K+
        (N true).rank*(moments (N true)).rank^K*(moments S.transpose).rank^K := by
      gcongr <;> apply other
    _ = _ := (Nat.add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ bound

/-- The input holder, test rows and orientation can change on every hard
rectangle. The parameters d and K are measured against the original problem. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (K c d : ℕ)
    (positive : 0<K) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ (moments (sectionMatrix (signMatrix M) P Q)).rank≤K*(sectionMatrix (signMatrix M) P Q).rank ∨
        (moments (sectionMatrix (signMatrix M) P Q).transpose).rank≤K*(sectionMatrix (signMatrix M) P Q).rank) :
    ∃ p : Protocol X Y,p.cost≤4*((4*K+1)*d+max c 3)+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let μ (P : Finset X) (Q : Finset Y) := mass (sectionMatrix A P Q) K
  have sg (x : X) (y : Y) : (A x y)^2=1 := QuadraticColumnProtocol.entry_square M x y
  apply RankMassProtocol.protocol M μ (max c 3) ((4*K+1)*d) (fun _ _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  · intro P Q
    by_cases hard : 1<(sectionMatrix A P Q).rank
    · rcases localData P Q hard with done|cols|rows
      · obtain ⟨p,le,ok⟩ := done
        exact Or.inl ⟨p,le.trans (Nat.le_max_left ..),ok⟩
      · exact Or.inr (Or.inr (col_step A sg P Q K positive hard cols))
      · let S := sectionMatrix A P Q
        have normal : (sectionMatrix A.transpose Q P).rank = S.rank := Matrix.rank_transpose S
        obtain ⟨tag,cut⟩ := col_step A.transpose (fun y x ↦ sg x y) Q P K positive (normal ▸ hard) (by rw [normal]; exact rows)
        refine Or.inr (Or.inl ⟨tag,?_⟩)
        change mass (sectionMatrix A (MultiplicativeFoldProtocol.side P tag false) Q).transpose K+
          mass (sectionMatrix A (MultiplicativeFoldProtocol.side P tag true) Q).transpose K≤mass S.transpose K at cut
        simpa only [mass_swap] using cut
    · apply Or.inl
      apply SignedRankTerminal.cheap M binary P Q
      exact le_trans (show (sectionMatrix A P Q).rank+2≤3 by omega) (Nat.le_max_right ..)
  · let S := sectionMatrix A univ univ
    have r : S.rank≤2^d := (IntegerRankReduction.submatrix_le A _ _).trans ((sign_rank M binary).trans top)
    have a : (moments S).rank≤(2^d)^2 := (moment_le S).trans (Nat.pow_le_pow_left r 2)
    have b : (moments S.transpose).rank≤(2^d)^2 := (moment_le S.transpose).trans (Nat.pow_le_pow_left ((Matrix.rank_transpose S).le.trans r) 2)
    apply max_le Nat.one_le_two_pow
    calc
      S.rank*(moments S).rank^K*(moments S.transpose).rank^K ≤ 2^d*((2^d)^2)^K*((2^d)^2)^K := by gcongr
      _ = 2^((4*K+1)*d) := by simp only [←pow_mul,←pow_add]; congr 1; ring

end LogRank.MomentRatioProtocol
