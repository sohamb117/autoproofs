import proofs.LogRank.BoundedWitnessProtocol
import proofs.LogRank.SignedRankTerminal
import proofs.LogRank.HammingRigidityCorners
import proofs.LogRank.QuadraticSupportProtocol
import proofs.LogRank.NamedWitnessProtocol

/-! A sign factorization may use arbitrary real coefficients even when only a few
rank-one summands are simultaneously active. The players identify the active
coordinate set by querying successively smaller candidate sets. On a transcript
rectangle where the support is known, the remaining sign rank is bounded by
the size of that support. No real coefficient needs to be communicated. -/

namespace LogRank.SparseFactorProtocol

open Finset Matrix UniversalCompletion ProtocolRefine
open scoped Classical
noncomputable section

variable {X Y I : Type*} [Fintype I]

private def candidates (U : Finset I) (t : ℕ) : Finset (SignedPivotCover.Index I t) :=
  univ.filter (fun w ↦ w.val⊆U)

private def label (t : ℕ) (w : SignedPivotCover.Index I t) : ℤ :=
  ((Fintype.equivFin _ w).val : ℤ)+1

private theorem label_inj (t : ℕ) : Function.Injective (label (I:=I) t) := by
  intro w v h
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  simp only [label,add_left_inj,Nat.cast_inj] at h
  exact h

private theorem label_ne (t : ℕ) (w : SignedPivotCover.Index I t) : label t w ≠ 0 := by
  unfold label
  positivity

private theorem classification (A B : Finset I) (t : ℕ) (bound : (A∩B).card≤t) :
    let W := candidates A t∩candidates B t
    W.card≤1 ∧
      ((∑ w∈W,label t w)=0 ∧ (A∩B).card<t ∨
      ∃ w : SignedPivotCover.Index I t,(∑ v∈W,label t v)=label t w ∧ A∩B=w.val) := by
  classical
  let W := candidates A t∩candidates B t
  have mem (w : SignedPivotCover.Index I t) : w∈W ↔ w.val⊆A∩B := by
    simp only [W,candidates,mem_inter,mem_filter,mem_univ,true_and,subset_inter_iff]
  have size (w : SignedPivotCover.Index I t) : w.val.card=t := (mem_powersetCard.mp w.property).2
  have eqset (w : SignedPivotCover.Index I t) (hw : w∈W) : w.val=A∩B :=
    eq_of_subset_of_card_le ((mem w).mp hw) (bound.trans_eq (size w).symm)
  change W.card≤1 ∧ _
  by_cases eq : (A∩B).card=t
  · let w : SignedPivotCover.Index I t := ⟨A∩B,mem_powersetCard.mpr ⟨subset_univ _,eq⟩⟩
    have one : W={w} := by
      ext v
      rw [mem_singleton]
      constructor
      · intro hv; exact Subtype.ext (eqset v hv)
      · intro h; rw [h]; exact (mem w).mpr Subset.rfl
    refine ⟨by simp [one],Or.inr ⟨w,?_,rfl⟩⟩
    change (∑ v∈W,label t v)=label t w
    simp [one]
  · have empty : W=∅ := by
      rw [← not_nonempty_iff_eq_empty]
      rintro ⟨w,hw⟩
      exact eq ((congrArg card (eqset w hw)).symm.trans (size w))
    refine ⟨by simp [empty],Or.inl ⟨?_,by omega⟩⟩
    change (∑ v∈W,label t v)=0
    simp [empty]

/-- A continuation can depend on the publicly identified support. This
form also permits an input-independent coordinate set to be carried
into every terminal rectangle without enumerating its active subsets. -/
theorem recover [Fintype X] [Fintype Y] (A : X→Finset I) (B : Y→Finset I)
    (goal : X→Y→ℤ) (k l b : ℕ) (labels : Fintype.card I≤2^l)
    (bounded : ∀ x y,(A x∩B y).card≤k)
    (terminal : ∀ P Q (J : Finset I),J.card≤k →
      (∀ x∈P,∀ y∈Q,A x∩B y⊆J) → Solves goal P Q b) :
    ∃ p : Protocol X Y,p.cost≤BoundedWitnessProtocol.bits k l+b ∧
      ∀ x y,p.eval x y=goal x y := by
  classical
  let h := l*k+1
  let c := h*(2*h+1)
  have go (t : ℕ) (small : t≤k) (P : Finset X) (Q : Finset Y)
      (bound : ∀ x∈P,∀ y∈Q,(A x∩B y).card≤t) : Solves goal P Q (t*c+b) := by
    induction t generalizing P Q with
    | zero =>
      simp only [zero_mul,zero_add]
      apply terminal P Q ∅ (by simp)
      intro x hx y hy
      have z := card_eq_zero.mp (Nat.le_zero.mp (bound x hx y hy))
      simp [z]
    | succ t ih =>
      let U (x : X) := if x∈P then candidates (A x) (t+1) else ∅
      let V (y : Y) := if y∈Q then candidates (B y) (t+1) else ∅
      have single (x y) : (U x∩V y).card≤1 := by
        by_cases hx:x∈P <;> by_cases hy:y∈Q
        · simpa only [U,V,if_pos hx,if_pos hy] using (classification _ _ _ (bound x hx y hy)).1
        all_goals simp [U,V,hx,hy]
      have names : Fintype.card (SignedPivotCover.Index I (t+1))+1≤2^h := by
        rw [SignedPivotCover.index_card]
        have a := (Nat.choose_le_pow (Fintype.card I) (t+1)).trans (Nat.pow_le_pow_left labels _)
        rw [←pow_mul] at a
        have d := a.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left l small))
        have := Nat.two_pow_pos (l*k)
        dsimp only [h]; rw [pow_succ]; omega
      obtain ⟨p,cost,ev⟩ := NamedWitnessProtocol.protocol U V (label (t+1)) single h names
      obtain ⟨q,depth,correct⟩ : Solves goal P Q (p.cost+(t*c+b)) := by
        apply ProtocolRefine.refine
        intro L subL S subS z fixed
        have state (x) (hx : x∈L) (y) (hy : y∈S) :
            z=0 ∧ (A x∩B y).card<t+1 ∨
              ∃ w : SignedPivotCover.Index I (t+1),z=label (t+1) w ∧ A x∩B y=w.val := by
          have hz := (fixed x hx y hy).symm.trans (ev x y)
          simp only [U,V,if_pos (subL hx),if_pos (subS hy)] at hz
          rw [hz]
          exact (classification _ _ _ (bound x (subL hx) y (subS hy))).2
        by_cases named : ∃ w : SignedPivotCover.Index I (t+1),z=label (t+1) w
        · obtain ⟨w,hw⟩ := named
          have tail := terminal L S w.val ((mem_powersetCard.mp w.property).2.le.trans small) (by
            intro x hx y hy
            rcases state x hx y hy with ⟨miss,_⟩|⟨v,hv,eq⟩
            · exact ((label_ne _ w) (hw.symm.trans miss)).elim
            · have same := label_inj _ (hv.symm.trans hw)
              rw [eq,same])
          obtain ⟨q,hq,ok⟩ := tail
          exact ⟨q,by omega,ok⟩
        · apply ih (by omega) L S
          intro x hx y hy
          rcases state x hx y hy with ⟨_,lt⟩|⟨v,hv,_⟩
          · omega
          · exact (named ⟨v,hv⟩).elim
      refine ⟨q,?_,correct⟩
      change p.cost≤c at cost
      rw [Nat.succ_mul]; omega
  obtain ⟨p,cost,ev⟩ := go k le_rfl univ univ (fun x _ y _ ↦ bounded x y)
  exact ⟨p,cost,fun x y ↦ ev x (mem_univ _) y (mem_univ _)⟩

def support (a : I→ℝ) : Finset I := univ.filter (fun i ↦ a i≠0)

/-- The protocol tolerates an arbitrary real background of rank d. The
worst-case communication for k active additional factors of width r is
k h (2h+1)+d+k+2 for h=k⌈log₂r⌉+1. -/
theorem background [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (a : X→I→ℝ) (b : Y→I→ℝ)
    (N : Matrix X Y ℝ)
    (factor : ∀ x y,MultiplicativeFoldProtocol.signMatrix M x y=N x y+∑ i,a x i*b y i)
    (k l : ℕ) (labels : Fintype.card I≤2^l)
    (bounded : ∀ x y,(support (a x)∩support (b y)).card≤k) :
    ∃ p : Protocol X Y,p.cost≤BoundedWitnessProtocol.bits k l+(N.rank+k+2) ∧
      ∀ x y,p.eval x y=M x y := by
  classical
  apply recover (fun x ↦ support (a x)) (fun y ↦ support (b y)) M k l (N.rank+k+2) labels bounded
  intro P Q J card active
  apply SignedRankTerminal.cheap M binary P Q
  let U : Matrix P J ℝ := fun x i ↦ a x.val i.val
  let V : Matrix J Q ℝ := fun i y ↦ b y.val i.val
  have rep : RankCutProtocol.sectionMatrix (MultiplicativeFoldProtocol.signMatrix M) P Q=RankCutProtocol.sectionMatrix N P Q+U*V := by
    ext x y
    change MultiplicativeFoldProtocol.signMatrix M x.val y.val=N x.val y.val+∑ i : J,a x.val i.val*b y.val i.val
    rw [factor,Finset.sum_coe_sort J (fun i ↦ a x.val i*b y.val i)]
    congr 1
    symm
    apply sum_subset (subset_univ _)
    intro i _ miss
    by_contra h
    exact miss (active x.val x.property y.val y.property (by
      simp only [support,mem_inter,mem_filter,mem_univ,true_and]
      exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩))
  rw [rep]
  have rank := (Matrix.rank_mul_le_left U (-V)).trans (Matrix.rank_le_card_width U)
  rw [Fintype.card_coe,Matrix.mul_neg] at rank
  have retained := IntegerRankReduction.submatrix_le N (Subtype.val : P→X) (Subtype.val : Q→Y)
  have whole := HammingRigidityCorners.rank_sub_le (RankCutProtocol.sectionMatrix N P Q) (U*(-V))
  rw [Matrix.mul_neg,sub_neg_eq_add] at whole
  change (RankCutProtocol.sectionMatrix N P Q).rank≤N.rank at retained
  omega

/-- A row-only test for the cross-support bound. On every row support of
size greater than k it suffices to find one pair whose coordinate monomial
belongs to the span of squared row-form differences. -/
def rowTest (a : X→I→ℝ) (k : ℕ) : Prop :=
  ∀ x (T : Finset I),T⊆support (a x) → k<T.card →
    ∃ i∈T,∃ j∈T,i≠j ∧ (fun v : I→ℝ ↦ v i*v j)∈QuadraticSupportProtocol.differences a

theorem support_bound (a : X→I→ℝ) (b : Y→I→ℝ) (k : ℕ) (test : rowTest a k)
    (signs : ∀ x y,QuadraticSupportProtocol.inner (a x) (b y)=1 ∨
      QuadraticSupportProtocol.inner (a x) (b y)= -1) (x : X) (y : Y) :
    (support (a x)∩support (b y)).card≤k := by
  classical
  by_contra! high
  obtain ⟨i,hi,j,hj,_,cert⟩ := test x _ inter_subset_left high
  have zero := QuadraticSupportProtocol.vanishes a (b y) (fun z ↦ signs z y) cert
  exact mul_ne_zero (mem_filter.mp (mem_inter.mp hi).2).2 (mem_filter.mp (mem_inter.mp hj).2).2 zero

/-- The row-only quadratic test gives a public-output deterministic
protocol even if both row and column quadratic moment spaces are large. -/
theorem of_row_test [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (a : X→I→ℝ) (b : Y→I→ℝ)
    (factor : ∀ x y,MultiplicativeFoldProtocol.signMatrix M x y=QuadraticSupportProtocol.inner (a x) (b y))
    (k l : ℕ) (labels : Fintype.card I≤2^l) (test : rowTest a k) :
    ∃ p : Protocol X Y,p.cost≤BoundedWitnessProtocol.bits k l+(k+2) ∧
      ∀ x y,p.eval x y=M x y := by
  classical
  have signs (x y) : QuadraticSupportProtocol.inner (a x) (b y)=1 ∨
      QuadraticSupportProtocol.inner (a x) (b y)= -1 := by
    rw [←factor]
    change XorCoverProtocol.phase _=1 ∨ XorCoverProtocol.phase _= -1
    unfold XorCoverProtocol.phase
    split <;> simp
  obtain ⟨p,c,ev⟩ := background M binary a b 0 (fun x y ↦ by
    simpa only [Matrix.zero_apply,zero_add] using factor x y) k l labels (support_bound a b k test signs)
  exact ⟨p,by simpa using c,ev⟩

end
end LogRank.SparseFactorProtocol
