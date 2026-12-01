import proofs.LogRank.RankOverlapBudget
import proofs.LogRank.SignedRankTerminal

/-! A common flip pattern among pairs of sign rows gives separate rank
losses on its two column classes. The ranks of the row differences and
row sums measure the two losses independently. -/

namespace LogRank.ParallelChordRank

open Matrix Submodule

variable {K X Y I J : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Restricting columns kills every row of the witness matrix. Its
entire rank is therefore lost if its rows belong to the original row span. -/
theorem loss (M : Matrix X Y K) (W : Matrix I Y K) (f : J → Y)
    (inside : ∀ i, W.row i ∈ span K (Set.range M.row))
    (zero : ∀ i j, W i (f j) = 0) :
    (M.submatrix id f).rank + W.rank ≤ M.rank := by
  let V := span K (Set.range M.row)
  let U := span K (Set.range W.row)
  let F := LinearMap.funLeft K K f
  have included : U ≤ V := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inside i)
  have killed : U ≤ LinearMap.ker F := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact funext (zero i)
  let inject : U →ₗ[K] LinearMap.ker (F.domRestrict V) :=
    { toFun := fun u ↦ ⟨⟨u.val,included u.property⟩,killed u.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have bound := LinearMap.finrank_le_finrank_of_injective (f := inject)
    (fun _ _ h ↦ Subtype.ext (congrArg (fun v ↦ v.val.val) h))
  have projected : V.map F = span K (Set.range (M.submatrix id f).row) := by
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have dims := (F.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, projected] at dims
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact (Nat.add_le_add_left bound _).trans dims.le

def sums (M : Matrix X Y K) (a b : I → X) : Matrix I Y K :=
  fun i y ↦ M (a i) y + M (b i) y

def diffs (M : Matrix X Y K) (a b : I → X) : Matrix I Y K :=
  fun i y ↦ M (a i) y - M (b i) y

theorem loss_agreement (M : Matrix X Y K) (a b : I → X) (f : J → Y)
    (same : ∀ i j, M (a i) (f j) = M (b i) (f j)) :
    (M.submatrix id f).rank + (diffs M a b).rank ≤ M.rank := by
  apply loss
  · intro i
    exact (span K (Set.range M.row)).sub_mem (subset_span ⟨a i,rfl⟩) (subset_span ⟨b i,rfl⟩)
  · intro i j
    exact sub_eq_zero.mpr (same i j)

theorem loss_opposition (M : Matrix X Y K) (a b : I → X) (f : J → Y)
    (opposite : ∀ i j, M (a i) (f j) = -M (b i) (f j)) :
    (M.submatrix id f).rank + (sums M a b).rank ≤ M.rank := by
  apply loss
  · intro i
    exact (span K (Set.range M.row)).add_mem (subset_span ⟨a i,rfl⟩) (subset_span ⟨b i,rfl⟩)
  · intro i j
    exact add_eq_zero_iff_eq_neg.mpr (opposite i j)

/-- Nonzero parallel differences give the same disagreement set. Equal
squared entries turn disagreement into opposition on this set. -/
theorem parallel_losses {L : Type*} [Fintype L] (M : Matrix X Y K)
    (squares : ∀ x y, M x y ^ 2 = 1) (a b : I → X) (v : Y → K) (scale : I → K)
    (nonzero : ∀ i, scale i ≠ 0)
    (parallel : ∀ i y, M (a i) y - M (b i) y = scale i * v y)
    (f : J → Y) (g : L → Y) (unchanged : ∀ j, v (f j) = 0) (changed : ∀ j, v (g j) ≠ 0) :
    (M.submatrix id f).rank + (diffs M a b).rank ≤ M.rank ∧
    (M.submatrix id g).rank + (sums M a b).rank ≤ M.rank := by
  constructor
  · apply loss_agreement
    intro i j
    apply sub_eq_zero.mp
    simp [parallel,unchanged]
  · apply loss_opposition
    intro i j
    have unequal : M (a i) (g j) - M (b i) (g j) ≠ 0 := by
      rw [parallel]
      exact mul_ne_zero (nonzero i) (changed j)
    have product : (M (a i) (g j) - M (b i) (g j)) * (M (a i) (g j) + M (b i) (g j)) = 0 := by
      rw [mul_comm, ← sq_sub_sq, squares, squares, sub_self]
    exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp product).resolve_left unequal)

/-- All endpoints from the chosen row pairs, allowing repeated labels. -/
abbrev endpoints (M : Matrix X Y K) (a b : I → X) := M.submatrix (Sum.elim a b) id

/-- On the false class a pair agrees, and on the true class it is opposite. -/
def Pattern (M : Matrix X Y K) (a b : I → X) (tag : Y → Bool) : Prop :=
  ∀ i y, M (a i) y = if tag y then -M (b i) y else M (b i) y

omit [Fintype X] [Fintype Y] [Fintype I] in
private theorem span_vanish (W : Matrix I Y K) (y : Y) (zero : ∀ i, W i y = 0) :
    ∀ z ∈ span K (Set.range W.row), z y = 0 := by
  have incl : span K (Set.range W.row) ≤ LinearMap.ker (LinearMap.proj (R:=K) (φ:=fun _ : Y ↦ K) y) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact zero i
  exact fun _ h ↦ incl h

omit [Fintype X] in
/-- The endpoint span is the direct sum of the row-sum and row-difference
spans. Its rank is exactly the combined guaranteed rank losses. -/
theorem endpoint_rank (M : Matrix X Y K) (a b : I → X) (tag : Y → Bool)
    (matched : Pattern M a b tag) (two : (2:K) ≠ 0) :
    (endpoints M a b).rank = (diffs M a b).rank + (sums M a b).rank := by
  let D := span K (Set.range (diffs M a b).row)
  let S := span K (Set.range (sums M a b).row)
  let E := span K (Set.range (endpoints M a b).row)
  have left (i : I) : M.row (a i) ∈ E := subset_span ⟨Sum.inl i,rfl⟩
  have right (i : I) : M.row (b i) ∈ E := subset_span ⟨Sum.inr i,rfl⟩
  have total : D ⊔ S = E := by
    apply le_antisymm
    · apply sup_le
      · exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact E.sub_mem (left i) (right i))
      · exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact E.add_mem (left i) (right i))
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      cases i with
      | inl i =>
        apply ((D ⊔ S).smul_mem_iff two).mp
        have repr : (2:K) • M.row (a i) = (diffs M a b).row i + (sums M a b).row i := by
          funext y
          change 2*M (a i) y = (M (a i) y-M (b i) y)+(M (a i) y+M (b i) y)
          ring
        rw [show (endpoints M a b).row (Sum.inl i)=M.row (a i) from rfl,repr]
        exact Submodule.add_mem_sup (subset_span ⟨i,rfl⟩) (subset_span ⟨i,rfl⟩)
      | inr i =>
        apply ((D ⊔ S).smul_mem_iff two).mp
        have repr : (2:K) • M.row (b i) = -(diffs M a b).row i + (sums M a b).row i := by
          funext y
          change 2*M (b i) y = -(M (a i) y-M (b i) y)+(M (a i) y+M (b i) y)
          ring
        rw [show (endpoints M a b).row (Sum.inr i)=M.row (b i) from rfl,repr]
        exact Submodule.add_mem_sup (D.neg_mem (subset_span ⟨i,rfl⟩)) (subset_span ⟨i,rfl⟩)
  have separated : D ⊓ S = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    change z=0
    funext y
    cases hy : tag y with
    | false =>
      apply span_vanish (diffs M a b) y _ z hz.1
      intro i
      exact sub_eq_zero.mpr (by simpa only [hy, Bool.false_eq_true, if_false] using matched i y)
    | true =>
      apply span_vanish (sums M a b) y _ z hz.2
      intro i
      exact add_eq_zero_iff_eq_neg.mpr (by simpa only [hy, if_true] using matched i y)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq D S
  rw [total,separated,finrank_bot,Nat.add_zero] at dim
  simpa only [E,D,S,← Matrix.rank_eq_finrank_span_row] using dim

/-- The matched endpoints span all but w dimensions. Both of the
complementary sum and difference spaces have positive dimension. -/
def Certificate (M : Matrix X Y K) (w : ℕ) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → X) (tag : Y → Bool), Pattern M a b tag ∧
    0 < (diffs M a b).rank ∧ 0 < (sums M a b).rank ∧ M.rank ≤ (endpoints M a b).rank + w

omit [Fintype X] in
/-- Nonzero parallel differences span precisely their common line. -/
theorem parallel_diff_rank (M : Matrix X Y K) (a b : I → X) (v : Y → K)
    (scale : I → K) (i₀ : I) (nonzero : scale i₀ ≠ 0) (direction : v ≠ 0)
    (parallel : ∀ i y, M (a i) y - M (b i) y = scale i * v y) :
    (diffs M a b).rank = 1 := by
  let U := span K (Set.range (diffs M a b).row)
  have same (i : I) : (diffs M a b).row i = scale i • v := funext (parallel i)
  have space : U = span K {v} := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [same]
      exact (span K {v}).smul_mem _ (subset_span (Set.mem_singleton _))
    · apply span_le.mpr
      rintro _ ⟨⟩
      apply (U.smul_mem_iff nonzero).mp
      rw [← same]
      exact subset_span ⟨i₀,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row]
  change Module.finrank K U = 1
  rw [space]
  exact finrank_span_singleton direction

omit [Fintype X] in
/-- A nonzero common chord direction and near-full rank of the midpoints
give the protocol certificate. Doubling the midpoints yields the sums. -/
theorem parallel_certificate (M : Matrix X Y K) (squares : ∀ x y, M x y ^ 2 = 1)
    (n w : ℕ) (a b : Fin n → X) (v : Y → K) (scale : Fin n → K)
    (i₀ : Fin n) (nonzero : ∀ i, scale i ≠ 0) (direction : v ≠ 0)
    (parallel : ∀ i y, M (a i) y - M (b i) y = scale i * v y) (two : (2:K) ≠ 0)
    (hard : w+1 < M.rank) (enough : M.rank ≤ (sums M a b).rank+w+1) : Certificate M w := by
  classical
  let tag (y : Y) := decide (v y ≠ 0)
  have matched : Pattern M a b tag := by
    intro i y
    by_cases e : v y=0
    · simp only [tag,e,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
      exact sub_eq_zero.mp (by rw [parallel,e,mul_zero])
    · simp only [tag,decide_eq_true e,if_true]
      have neq : M (a i) y - M (b i) y ≠ 0 := by rw [parallel]; exact mul_ne_zero (nonzero i) e
      have prod : (M (a i) y+M (b i) y)*(M (a i) y-M (b i) y)=0 := by
        rw [←sq_sub_sq,squares,squares,sub_self]
      exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp prod).resolve_right neq)
  have one := parallel_diff_rank M a b v scale i₀ (nonzero i₀) direction parallel
  have eqn := endpoint_rank M a b tag matched two
  exact ⟨n,a,b,tag,matched,by omega,by omega,by omega⟩

open Finset RankCutProtocol UniversalCompletion MultiplicativeFoldProtocol

omit [Fintype X] [Fintype Y] in
theorem col_slack (A : Matrix X Y K) (P : Finset X) (Q : Finset Y) (w : ℕ)
    (two : (2 : K) ≠ 0) (cert : Certificate (sectionMatrix A P Q) w) :
    RankMassProtocol.ColSlack (fun R T ↦ (sectionMatrix A R T).rank) w P Q := by
  classical
  let M := sectionMatrix A P Q
  obtain ⟨n,a,b,t,matched,positiveDiff,positiveSum,covers⟩ := cert
  let tag (y:Y) := if h:y∈Q then t ⟨y,h⟩ else false
  let T (bit : Bool) := MultiplicativeFoldProtocol.side Q tag bit
  let f (bit : Bool) (y:T bit) : Q := ⟨y.val,(mem_filter.mp y.property).1⟩
  have single (bit : Bool) (y:T bit) : t (f bit y) = bit := by
    have h := (mem_filter.mp y.property).2
    simpa only [tag,dif_pos (mem_filter.mp y.property).1,f] using h
  have off := loss_agreement M a b (f false) (fun i y ↦ by simpa [single] using matched i (f false y))
  have onSide := loss_opposition M a b (f true) (fun i y ↦ by simpa [single] using matched i (f true y))
  have dim := endpoint_rank M a b t matched two
  let r (bit : Bool) := (M.submatrix id (f bit)).rank
  change r false + (diffs M a b).rank ≤ M.rank at off
  change r true + (sums M a b).rank ≤ M.rank at onSide
  change M.rank ≤ (endpoints M a b).rank + w at covers
  change 0 < (sums M a b).rank at positiveSum
  change 0 < (diffs M a b).rank at positiveDiff
  refine ⟨tag,fun bit ↦ ?_,show r false + r true ≤ M.rank+w by omega⟩
  change r bit<M.rank
  cases bit <;> omega

/-- At each large-rank rectangle the witness can be oriented in either
direction, and its endpoints may depend on the rectangle. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w d c : ℕ)
    (top : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y), w+1 < (sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ Certificate (sectionMatrix (signMatrix M) P Q) w ∨
        Certificate (sectionMatrix (signMatrix M) P Q).transpose w) :
    ∃ p : Protocol X Y, p.cost ≤ 4*(d+max c (w+3))+1 ∧ ∀ x y, p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let ρ (P : Finset X) (Q : Finset Y) := (sectionMatrix A P Q).rank
  apply RankMassProtocol.of_slack M ρ w (max c (w+3)) d
  · intro P Q low
    apply SignedRankTerminal.cheap M binary P Q
    change (sectionMatrix A P Q).rank ≤ w+1 at low
    exact (Nat.add_le_add_right low 2).trans (Nat.le_max_right ..)
  · intro P Q hard
    rcases localData P Q hard with done|cols|rows
    · obtain ⟨p,cost,ok⟩ := done
      exact Or.inl ⟨p,cost.trans (Nat.le_max_left ..),ok⟩
    · exact Or.inr (Or.inr (col_slack A P Q w (by norm_num) cols))
    · obtain ⟨tag,down,add⟩ := col_slack A.transpose Q P w (by norm_num) rows
      refine Or.inr (Or.inl ⟨tag,fun bit ↦ ?_,?_⟩)
      · have h := down bit
        change (sectionMatrix A (MultiplicativeFoldProtocol.side P tag bit) Q).transpose.rank <
          (sectionMatrix A P Q).transpose.rank at h
        simpa only [Matrix.rank_transpose] using h
      · change (sectionMatrix A (MultiplicativeFoldProtocol.side P tag false) Q).transpose.rank +
          (sectionMatrix A (MultiplicativeFoldProtocol.side P tag true) Q).transpose.rank ≤
          (sectionMatrix A P Q).transpose.rank+w at add
        simpa only [Matrix.rank_transpose] using add
  · apply max_le Nat.one_le_two_pow
    exact (Nat.sub_le ..).trans ((IntegerRankReduction.submatrix_le A _ _).trans ((sign_rank M binary).trans top))

end LogRank.ParallelChordRank
