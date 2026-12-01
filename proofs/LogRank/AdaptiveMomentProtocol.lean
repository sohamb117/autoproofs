import proofs.LogRank.MomentRatioProtocol
import proofs.LogRank.MomentRankPowers
import proofs.LogRank.MomentMenuBudget

/-! Both the speaker and the degree of the product-rank test may change
on each hard rectangle. Every degree in the finite list is measured on
the actual restricted sign matrix. -/

namespace LogRank.AdaptiveMomentProtocol

open Matrix Finset RankCutProtocol MultiplicativeFoldProtocol UniversalCompletion
open HigherSignMoments MomentQueryDescent MomentRatioStructure

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def level (S : Matrix X Y ℝ) (K j : ℕ) := max 1 ((raw S j).rank*(raw S (j+1)).rank^K)

noncomputable def oneSide (S : Matrix X Y ℝ) (K L : ℕ) := ∏ j : Fin L, level S K (j.val+1)

noncomputable def mass (S : Matrix X Y ℝ) (K L : ℕ) := oneSide S K L * oneSide S.transpose K L

def slow (S : Matrix X Y ℝ) (K L : ℕ) := ∃ i : Fin L,(raw S (i.val+1+1)).rank≤K*(raw S (i.val+1)).rank

theorem level_mono {U V : Type*} [Fintype U] [Fintype V] (S : Matrix X Y ℝ) (f : U→X) (g : V→Y) (K j : ℕ) :
    level (S.submatrix f g) K j≤level S K j := by
  apply max_le_max le_rfl
  exact Nat.mul_le_mul (MomentRankPowers.restriction S f g j)
    (Nat.pow_le_pow_left (MomentRankPowers.restriction S f g (j+1)) K)

theorem side_mono {U V : Type*} [Fintype U] [Fintype V] (S : Matrix X Y ℝ) (f : U→X) (g : V→Y) (K L : ℕ) :
    oneSide (S.submatrix f g) K L≤oneSide S K L := prod_le_prod' (fun i _ ↦ level_mono S f g K (i.val+1))

omit [Fintype X] in
theorem side_pos (S : Matrix X Y ℝ) (K L : ℕ) : 0<oneSide S K L :=
  Finset.prod_pos (fun _ _ ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))

private theorem mass_swap (S : Matrix X Y ℝ) (K L : ℕ) : mass S.transpose K L=mass S K L := Nat.mul_comm ..

theorem mass_pos (S : Matrix X Y ℝ) (K L : ℕ) : 0 < mass S K L :=
  Nat.mul_pos (side_pos S K L) (side_pos S.transpose K L)

theorem mass_mono {U V : Type*} [Fintype U] [Fintype V] (S : Matrix X Y ℝ)
    (f : U → X) (g : V → Y) (K L : ℕ) : mass (S.submatrix f g) K L ≤ mass S K L :=
  Nat.mul_le_mul (side_mono S f g K L) (side_mono S.transpose g f K L)

theorem level_eq [Nonempty X] [Nonempty Y] (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (K j : ℕ) :
    level S K j = (raw S j).rank*(raw S (j+1)).rank^K :=
  max_eq_right (Nat.mul_pos (MomentRankPowers.positive S sg j) (pow_pos (MomentRankPowers.positive S sg (j+1)) K))

omit [Fintype X] [Fintype Y] in
theorem column (A : Matrix X Y ℝ) (sg : ∀ x y,(A x y)^2=1) (P : Finset X) (Q : Finset Y)
    (K L : ℕ) (pos : 0<K) (hard : 1<(sectionMatrix A P Q).rank) (cert : slow (sectionMatrix A P Q) K L) :
    RankMassProtocol.Col (fun H T ↦ mass (sectionMatrix A H T) K L) P Q := by
  classical
  let S := sectionMatrix A P Q
  have sgn (x : P) (y : Q) : (S x y)^2=1 := sg x.val y.val
  obtain ⟨a,i,witness⟩ := informative S sgn hard
  obtain ⟨j,ratio⟩ := cert
  let k := j.val+1
  let t := disagreement S a i
  let tag (y : Y) := if h:y∈Q then t ⟨y,h⟩ else false
  let R (b : Bool) := MultiplicativeFoldProtocol.side Q tag b
  let g (b : Bool) (y : R b) : Q := ⟨y.val,(mem_filter.mp y.property).1⟩
  let N (b : Bool) : Matrix P (R b) ℝ := S.submatrix id (g b)
  have localTag (b : Bool) (y : R b) : t (g b y)=b := by
    simpa only [tag,dif_pos (mem_filter.mp y.property).1,g] using (mem_filter.mp y.property).2
  have child_eq (b : Bool) : level (N b) K k=(raw (N b) k).rank*(raw (N b) (k+1)).rank^K := by
    obtain ⟨y,hy⟩ := witness b
    letI : Nonempty P := ⟨a⟩
    letI : Nonempty (R b) := ⟨⟨y.val,mem_filter.mpr ⟨y.property,by simpa only [tag,dif_pos y.property] using hy⟩⟩⟩
    exact level_eq (N b) (fun x z ↦ sgn x (g b z)) K k
  letI : Nonempty P := ⟨a⟩
  letI : Nonempty Q := ⟨(witness false).choose⟩
  have drop (b : Bool) : (raw (N b) (k+1)).rank+(raw (N (!b)) k).rank≤(raw S (k+1)).rank :=
    raw_query S sgn a i b (g b) (g (!b)) k (localTag b) (localTag (!b))
  have split : level (N false) K k+level (N true) K k≤level S K k := by
    rw [child_eq,child_eq,level_eq S sgn]
    exact MomentRatioBudget.budget K _ _ _ _ _ _ pos (MomentRankPowers.positive S sgn k)
      (MomentRankPowers.restriction S id (g false) k) (MomentRankPowers.restriction S id (g true) k)
      (drop false) (drop true) ratio
  have first : oneSide (N false) K L+oneSide (N true) K L≤oneSide S K L :=
    MomentMenuBudget.product_split (fun i : Fin L ↦ level S K (i.val+1)) _ _ j
      (fun i ↦ level_mono S id (g false) K (i.val+1)) (fun i ↦ level_mono S id (g true) K (i.val+1)) split
  refine ⟨tag,?_⟩
  exact MomentMenuBudget.weighted _ _ _ _ _ _ first (side_mono S.transpose (g false) id K L) (side_mono S.transpose (g true) id K L)

omit [Fintype X] [Fintype Y] in
theorem row (A : Matrix X Y ℝ) (sg : ∀ x y, (A x y)^2 = 1) (P : Finset X) (Q : Finset Y)
    (K L : ℕ) (pos : 0 < K) (hard : 1 < (sectionMatrix A P Q).rank)
    (cert : slow (sectionMatrix A P Q).transpose K L) :
    RankMassProtocol.Row (fun H T ↦ mass (sectionMatrix A H T) K L) P Q := by
  let S := sectionMatrix A P Q
  have normal : (sectionMatrix A.transpose Q P).rank = S.rank := Matrix.rank_transpose S
  obtain ⟨tag,cut⟩ := column A.transpose (fun y x ↦ sg x y) Q P K L pos (normal ▸ hard) cert
  refine ⟨tag,?_⟩
  change mass (sectionMatrix A (MultiplicativeFoldProtocol.side P tag false) Q).transpose K L +
    mass (sectionMatrix A (MultiplicativeFoldProtocol.side P tag true) Q).transpose K L ≤
    mass S.transpose K L at cut
  simpa only [mass_swap] using cut

private theorem side_cap (S : Matrix X Y ℝ) (K L d : ℕ) (bound : S.rank≤2^d) :
    oneSide S K L≤2^(L*(L+K*(L+1))*d) := by
  apply MomentMenuBudget.menu_cap L K d (fun i ↦ (raw S (i.val+1)).rank) (fun i ↦ (raw S (i.val+1+1)).rank)
  · intro i
    exact (MomentRankPowers.power S _).trans ((Nat.pow_le_pow_left bound _).trans (Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)))
  · intro i
    exact (MomentRankPowers.power S _).trans ((Nat.pow_le_pow_left bound _).trans (Nat.pow_le_pow_right Nat.one_le_two_pow (by omega)))

theorem mass_cap (S : Matrix X Y ℝ) (K L d : ℕ) (bound : S.rank ≤ 2^d) :
    mass S K L ≤ 2^(2*(L*(L+K*(L+1))*d)) :=
  (Nat.mul_le_mul (side_cap S K L d bound)
    (side_cap S.transpose K L d ((Matrix.rank_transpose S).le.trans bound))).trans_eq
      (by rw [←pow_add]; congr 1; ring)

/-- An exact protocol from a bounded multiplicative jump at any one of the
first L degrees on either side of each hard restriction. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (K L c d : ℕ)
    (positive : 0<K) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (data : ∀ P Q,1<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ slow (sectionMatrix (signMatrix M) P Q) K L ∨ slow (sectionMatrix (signMatrix M) P Q).transpose K L) :
    ∃ p : Protocol X Y,p.cost≤4*(2*(L*(L+K*(L+1))*d)+max c 3)+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let μ (P : Finset X) (Q : Finset Y) := mass (sectionMatrix A P Q) K L
  have sg (x : X) (y : Y) : (A x y)^2=1 := QuadraticColumnProtocol.entry_square M x y
  apply RankMassProtocol.protocol M μ (max c 3) (2*(L*(L+K*(L+1))*d)) (fun _ _ ↦ mass_pos ..)
  · intro P Q
    by_cases hard : 1<(sectionMatrix A P Q).rank
    · rcases data P Q hard with done|cols|rows
      · obtain ⟨p,le,ok⟩ := done
        exact Or.inl ⟨p,le.trans (Nat.le_max_left ..),ok⟩
      · exact Or.inr (Or.inr (column A sg P Q K L positive hard cols))
      · exact Or.inr (Or.inl (row A sg P Q K L positive hard rows))
    · exact Or.inl (SignedRankTerminal.cheap M binary P Q _
        (le_trans (show (sectionMatrix A P Q).rank+2≤3 by omega) (Nat.le_max_right ..)))
  · let S := sectionMatrix A univ univ
    have r : S.rank≤2^d := (IntegerRankReduction.submatrix_le A _ _).trans ((sign_rank M binary).trans top)
    exact mass_cap S K L d r

/-- A matrix exceeding the adaptive communication bound contains a single
hard section with fast growth on both orientations at every tested level. -/
theorem hard_section (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (K L c d : ℕ)
    (positive : 0<K) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (difficult : ¬∃ p : Protocol X Y,p.cost≤4*(2*(L*(L+K*(L+1))*d)+max c 3)+1 ∧ ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X,∃ Q : Finset Y,let S := sectionMatrix (signMatrix M) P Q
      1<S.rank ∧ ¬Solves M P Q c ∧ ∀ i : Fin L,
        K*(raw S (i.val+1)).rank<(raw S (i.val+1+1)).rank ∧
        K*(raw S.transpose (i.val+1)).rank<(raw S.transpose (i.val+1+1)).rank := by
  classical
  by_contra absent
  apply difficult
  apply protocol M binary K L c d positive top
  intro P Q hard
  by_contra! failure
  obtain ⟨no,left,right⟩ := failure
  refine absent ⟨P,Q,hard,no,fun i ↦ ⟨?_,?_⟩⟩
  · exact lt_of_not_ge (fun h ↦ left ⟨i,h⟩)
  · exact lt_of_not_ge (fun h ↦ right ⟨i,h⟩)

end LogRank.AdaptiveMomentProtocol
