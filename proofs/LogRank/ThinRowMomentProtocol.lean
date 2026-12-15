import proofs.LogRank.ShatteredMomentSection
import proofs.LogRank.HigherMomentCount

/-! A one-way protocol from tests on a single row-section size. If a
large standard monomial survives, each of its subsets survives. At the
first forbidden size this produces an explicit section with maximal
quadratic growth. -/

namespace LogRank.ThinRowMomentProtocol

open Finset Matrix StandardMonomialBasis NormalizedSignMoments ShatteredMomentSection
open MultiplicativeFoldProtocol BilinearSignDimension UniversalCompletion

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Test exactly s nonanchor rows together with the fixed anchor. -/
def Thin (S : Matrix X Y ℝ) (x₀ : X) (s : ℕ) : Prop :=
  ∀ T : Finset X, T.card=s → x₀∉T →
    (moments (rowSection S x₀ T)).rank < 1+s+s.choose 2

/-- Every large retained support would give a tested section achieving
the forbidden threshold. -/
theorem selected_lt (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1)
    (s : ℕ) (test : Thin S x₀ s) (A : Finset X) (keep : A∈family (points S x₀)) :
    A.card<s := by
  by_contra! large
  obtain ⟨T,sub,size⟩ := A.exists_subset_card_eq large
  have selected := down_closed (points S x₀) sub keep
  have exact_rank := (ranks S x₀ signs T selected).2
  rw [size] at exact_rank
  exact (test T size (outside S x₀ signs T selected)).ne exact_rank

/-- Count the message alphabet. Normalization has at most a factor two
of ambiguity, corresponding to the sign of the full column. -/
theorem column_bound (M : Matrix X Y ℤ) (x₀ : X) (s : ℕ) (positive : 0<s)
    (test : Thin (signMatrix M) x₀ s) :
    (SignSubspaceLookup.columns M).card ≤ 2^((s-1)*Nat.clog 2 (signMatrix M).rank+1) := by
  classical
  let S := signMatrix M
  let pts := points S x₀
  let F := family pts
  have signs := QuadraticColumnProtocol.entry_square M
  have low : (F.filter (fun A ↦ A.card≤1)).card≤S.rank :=
    ((degree_count pts 1).trans (degree_one S x₀ signs)).le
  have emptyLayer : F.filter (fun A ↦ A.card=s) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro A mem
    obtain ⟨selected,sz⟩ := mem_filter.mp mem
    exact (selected_lt S x₀ signs s test A selected).ne sz
  have count := HigherMomentCount.count_power F (fun _ h _ sub ↦ down_closed pts sub h)
    S.rank s 0 s low (by rw [emptyLayer,card_empty]) (by simp) positive
  have original := profile_count M x₀
  rw [←card_family pts] at original
  exact original.trans ((Nat.mul_le_mul_left 2 count).trans_eq (by rw [pow_succ,Nat.mul_comm]))

/-- Bob announces a column index; Alice returns the output. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (x₀ : X) (s : ℕ) (positive : 0<s) (test : Thin (signMatrix M) x₀ s) :
    ∃ p : Protocol X Y,p.cost≤(s-1)*Nat.clog 2 (signMatrix M).rank+2 ∧ ∀ x y,p.eval x y=M x y :=
  SignSubspaceLookup.of_columns M binary _ (column_bound M x₀ s positive test)

/-- Express the communication cost in terms of the ordinary real rank of
the original zero-one matrix. -/
theorem protocol_real_rank (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (x₀ : X) (s : ℕ) (positive : 0<s) (test : Thin (signMatrix M) x₀ s) :
    ∃ p : Protocol X Y,p.cost≤(s-1)*Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+2 ∧
      ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,c,ok⟩ := protocol M binary x₀ s positive test
  exact ⟨p,c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (s-1)
    (Nat.clog_mono_right 2 (sign_rank M binary))) 2),ok⟩

private theorem triangular (K : ℕ) (positive : 0<K) :
    K*(1+2*K) < 1+2*K+(2*K).choose 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have twice := Nat.choose_succ_right_eq (2*k.succ) 1
  rw [Nat.choose_one_right,show 2*k.succ-1=2*k+1 by omega] at twice
  change (2*k.succ).choose 2 * 2 = _ at twice
  nlinarith only [twice]

omit [Fintype X] in
/-- A K-fold ratio bound is needed only on sections with 2K+1 rows
including the chosen anchor. -/
theorem thin_of_ratio (S : Matrix X Y ℝ) (x₀ : X) (K : ℕ) (positive : 0<K)
    (ratio : ∀ P : Finset X, x₀∈P → P.card=2*K+1 →
      (moments (S.submatrix (Subtype.val : P → X) id)).rank ≤
        K*(S.submatrix (Subtype.val : P → X) id).rank) : Thin S x₀ (2*K) := by
  intro T size absent
  have sz : (insert x₀ T).card=2*K+1 := by rw [card_insert_of_not_mem absent,size]
  have bound := ratio _ (mem_insert_self x₀ T) sz
  have upper := (rowSection S x₀ T).rank_le_card_height
  rw [Fintype.card_coe,sz, Nat.add_comm (2*K) 1] at upper
  exact (bound.trans (Nat.mul_le_mul_left K upper)).trans_lt (triangular K positive)

theorem protocol_of_ratio (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (x₀ : X) (K : ℕ) (positive : 0<K)
    (ratio : ∀ P : Finset X, x₀∈P → P.card=2*K+1 →
      (moments ((signMatrix M).submatrix (Subtype.val : P → X) id)).rank ≤
        K*((signMatrix M).submatrix (Subtype.val : P → X) id).rank) :
    ∃ p : Protocol X Y,p.cost≤(2*K-1)*Nat.clog 2 (signMatrix M).rank+2 ∧ ∀ x y,p.eval x y=M x y :=
  protocol M binary x₀ (2*K) (by omega) (thin_of_ratio _ x₀ K positive ratio)

end
end LogRank.ThinRowMomentProtocol
