import proofs.LogRank.UnambiguousCoverProtocol

/-! A row-side quadratic certificate for deterministic communication.

Suppose a real sign table has a width-r factorization by dot products.
For each pair of distinct coordinates used together by a row, require
the coordinate product to belong to the real span of the differences
of the squared row forms. Evaluation at any column kills this span.
The two factor supports consequently meet in one coordinate. Splitting
each coordinate by sign gives at most 2r unambiguous one-rectangles,
to which the Yannakakis protocol applies. -/

namespace LogRank.QuadraticSupportProtocol

open Finset UniversalCompletion
open scoped Classical
noncomputable section

variable {X Y I : Type*} [Fintype I]

def inner (u v : I → ℝ) := ∑ i,u i*v i

def squaredForm (u : I → ℝ) : (I → ℝ) → ℝ := fun v ↦ (inner u v)^2

def differences (a : X → I → ℝ) : Submodule ℝ ((I → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ x x',f=squaredForm (a x)-squaredForm (a x')}

/-- This condition can be checked using the row factors alone. -/
def Certificate (a : X → I → ℝ) : Prop :=
  ∀ x i j,i≠j → a x i≠0 → a x j≠0 →
    (fun v : I → ℝ ↦ v i*v j) ∈ differences a

theorem vanishes (a : X → I → ℝ) (v : I → ℝ)
    (signs : ∀ x,inner (a x) v=1 ∨ inner (a x) v= -1)
    {f : (I → ℝ) → ℝ} (hf : f ∈ differences a) : f v=0 := by
  let ev : ((I → ℝ) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v
  have inc : differences a ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,x',rfl⟩
    change (inner (a x) v)^2-(inner (a x') v)^2=0
    rw [sq_eq_one_iff.mpr (signs x),sq_eq_one_iff.mpr (signs x')]; ring
  exact inc hf

/-- Every column on which all squared row forms are one has exactly one
nonzero summand against each row. -/
theorem unique_coordinate (a : X → I → ℝ) (cert : Certificate a) (v : I → ℝ)
    (signs : ∀ x,inner (a x) v=1 ∨ inner (a x) v= -1) (x : X) :
    ∃! i,a x i*v i≠0 := by
  classical
  have some : ∃ i,a x i*v i≠0 := by
    by_contra! z
    have zero : inner (a x) v=0 := sum_eq_zero (fun i _ ↦ z i)
    rcases signs x with s|s <;> linarith
  obtain ⟨i,hi⟩ := some
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra diff
  have h := vanishes a v signs (cert x j i diff
    (left_ne_zero_of_mul hj) (left_ne_zero_of_mul hi))
  exact mul_ne_zero (right_ne_zero_of_mul hj) (right_ne_zero_of_mul hi) h

private def signedSupport (u : I → ℝ) : Finset (I×Bool) :=
  univ.filter (fun z ↦ u z.1≠0 ∧ z.2=decide (0<u z.1))

private theorem positive_product {u v : ℝ} (hu : u≠0) (hv : v≠0) :
    0<u*v ↔ decide (0<u)=decide (0<v) := by
  constructor
  · intro h
    rcases mul_pos_iff.mp h with ⟨p,q⟩|⟨p,q⟩
    · simp [p,q]
    · simp [not_lt_of_ge p.le,not_lt_of_ge q.le]
  · intro e
    by_cases p:0<u
    · have q : 0<v := by simpa [p] using e.symm
      exact mul_pos p q
    · have q : ¬0<v := by simpa [p] using e.symm
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt p) hu)
        (lt_of_le_of_ne (le_of_not_gt q) hv)

private theorem tagged_card (u v : I → ℝ) (one : ∃! i,u i*v i≠0) :
    (signedSupport u∩signedSupport v).card = if 0 < inner u v then 1 else 0 := by
  obtain ⟨i,hi,unique⟩ := one
  let S := signedSupport u∩signedSupport v
  have joint (z : I×Bool) : z∈S ↔
      u z.1≠0 ∧ v z.1≠0 ∧ z.2=decide (0<u z.1) ∧ z.2=decide (0<v z.1) := by
    simp only [S,signedSupport,mem_inter,mem_filter,mem_univ,true_and]; tauto
  have small : S.card≤1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨zu,zv,zsign,_⟩ := (joint _).mp hz
    obtain ⟨wu,wv,wsign,_⟩ := (joint _).mp hw
    have same := (unique z.1 (mul_ne_zero zu zv)).trans (unique w.1 (mul_ne_zero wu wv)).symm
    exact Prod.ext same (by rw [zsign,wsign,same])
  have value : inner u v=u i*v i := by
    apply sum_eq_single i
    · intro j _ hj
      exact not_ne_iff.mp (fun hn ↦ hj (unique j hn))
    · simp
  have hit : S.Nonempty ↔ 0 < inner u v := by
    rw [value]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨zu,zv,zsign,zsign'⟩ := (joint _).mp hz
      have same := unique z.1 (mul_ne_zero zu zv)
      simpa only [←same] using (positive_product zu zv).mpr (zsign.symm.trans zsign')
    · intro pos
      have hu := left_ne_zero_of_mul hi
      have hv := right_ne_zero_of_mul hi
      exact ⟨(i,decide (0<u i)),(joint _).mpr ⟨hu,hv,rfl,(positive_product hu hv).mp pos⟩⟩
  change S.card=_
  by_cases h:0 < inner u v
  · have pos := card_pos.mpr (hit.mpr h)
    rw [if_pos h]; omega
  · rw [if_neg h,card_eq_zero,←not_nonempty_iff_eq_empty]
    exact fun hs ↦ h (hit.mp hs)

/-- If 2r+1 ≤ 2^h, the Boolean table encoded by the two signs can be
computed in h(2h+1) bits. The factors can have arbitrary real entries. -/
theorem protocol (a : X → I → ℝ) (b : Y → I → ℝ) (bit : X → Y → Bool)
    (factor : ∀ x y,inner (a x) (b y)=if bit x y then 1 else -1)
    (cert : Certificate a) (h : ℕ) (labels : 2*Fintype.card I+1≤2^h) :
    ∃ p : Protocol X Y,p.cost≤h*(2*h+1) ∧
      ∀ x y,p.eval x y=if bit x y then (1:ℤ) else 0 := by
  classical
  have tagged (x : X) (y : Y) : (signedSupport (a x)∩signedSupport (b y)).card =
      if bit x y then 1 else 0 := by
    have signs (z : X) : inner (a z) (b y)=1 ∨ inner (a z) (b y)= -1 := by
      rw [factor]; cases bit z y <;> simp
    rw [tagged_card _ _ (unique_coordinate a cert _ signs x),factor]
    cases bit x y <;> norm_num
  obtain ⟨p,cost,ev⟩ := UnambiguousCoverProtocol.protocol
    (fun x ↦ signedSupport (a x)) (fun y ↦ signedSupport (b y))
    (fun x y ↦ by rw [tagged]; cases bit x y <;> simp) h (by simpa [Nat.mul_comm] using labels)
  refine ⟨p,cost,fun x y ↦ ?_⟩
  rw [ev,tagged]
  cases bit x y <;> rfl

end
end LogRank.QuadraticSupportProtocol
