import proofs.LogRank.MomentQueryDescent
import proofs.LogRank.QuadraticDeficitProtocol

/-! Every sign matrix of rank greater than one contains two rows whose
pointwise product gives a nonconstant Boolean query. Product ranks cannot
increase on rectangular restrictions and never exceed the squared rank. -/

namespace LogRank.MomentRatioStructure

open Finset Matrix Submodule BilinearSignDimension MomentQueryDescent QuadraticCoefficientSpace

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem same_bool (x z b : Bool) (hx : x≠b) (hz : z≠b) : x=z := by
  cases x <;> cases z <;> cases b <;> simp_all

private theorem sign_value {s : ℝ} (h : s^2=1) : s=1 ∨ s= -1 := by
  have z : (s-1)*(s+1)=0 := by nlinarith
  rcases mul_eq_zero.mp z with e|e <;> [left;right] <;> linarith

/-- A nonempty sign matrix has positive rank. -/
theorem positive [Nonempty X] [Nonempty Y] (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) :
    0<S.rank := by
  classical
  by_contra! h
  have z : Module.finrank ℝ (span ℝ (Set.range S.row))=0 := by rw [←S.rank_eq_finrank_span_row]; omega
  let x := Classical.choice (inferInstance : Nonempty X)
  let y := Classical.choice (inferInstance : Nonempty Y)
  have inside : S.row x∈span ℝ (Set.range S.row) := subset_span ⟨x,rfl⟩
  rw [Submodule.finrank_eq_zero.mp z,Submodule.mem_bot] at inside
  have eqn := congrFun inside y
  have sq := sg x y
  change S x y=0 at eqn
  rw [eqn] at sq
  norm_num at sq

/-- Exactly constant row ratios would make all rows signed copies of any
fixed anchor, forcing rank at most one. -/
theorem informative (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (hard : 1<S.rank) :
    ∃ a i : X,∀ b : Bool, ∃ y : Y,disagreement S a i y=b := by
  classical
  have hx : Nonempty X := Fintype.card_pos_iff.mp (lt_trans (by decide : 0<1) (hard.trans_le S.rank_le_card_height))
  have hy : Nonempty Y := Fintype.card_pos_iff.mp (lt_trans (by decide : 0<1) (hard.trans_le S.rank_le_card_width))
  let a := Classical.choice hx
  let y₀ := Classical.choice hy
  by_contra! fail
  let V := span ℝ ({S.row a} : Set (Y→ℝ))
  have incl : span ℝ (Set.range S.row)≤V := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨b,hb⟩ := fail a i
    have prod (y : Y) : S a y*S i y = S a y₀*S i y₀ := by
      have hsame : disagreement S a i y=disagreement S a i y₀ := same_bool _ _ b (hb y) (hb y₀)
      have h (u : Y) : (S a u*S i u)^2=1 := by rw [mul_pow,sg,sg,one_mul]
      unfold disagreement at hsame
      rcases sign_value (h y) with h1|h1 <;> rcases sign_value (h y₀) with h2|h2 <;>
        rw [h1,h2] at hsame ⊢ <;> norm_num at *
    have rep : S.row i=(S a y₀*S i y₀) • S.row a := by
      funext y
      change S i y=(S a y₀*S i y₀)*S a y
      rw [←prod y]
      linear_combination -(S i y)*(sg a y)
    rw [rep]
    exact V.smul_mem _ (subset_span (Set.mem_singleton _))
  have ne : S.row a≠0 := fun e ↦ by
    have eqn := congrFun e y₀
    have sq := sg a y₀
    change S a y₀=0 at eqn
    rw [eqn] at sq
    norm_num at sq
  have dim : Module.finrank ℝ V=1 := finrank_span_singleton ne
  rw [S.rank_eq_finrank_span_row] at hard
  exact (not_lt_of_ge ((Submodule.finrank_mono incl).trans_eq dim)) hard

/-- Ordered pair products restrict by applying the row map twice. -/
theorem moment_mono {U V : Type*} [Fintype U] [Fintype V] (S : Matrix X Y ℝ) (f : U→X) (g : V→Y) :
    (moments (S.submatrix f g)).rank≤(moments S).rank :=
  IntegerRankReduction.submatrix_le (moments S) (Prod.map f f) g

omit [Fintype X] [Fintype Y] in
theorem moment_sign (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (p : X×X) (y : Y) :
    (moments S p y)^2=1 := by
  change (S p.1 y*S p.2 y)^2=1
  rw [mul_pow,sg,sg,one_mul]

/-- Lift a rank-r column representation to r² products. -/
theorem moment_le (S : Matrix X Y ℝ) : (moments S).rank≤S.rank^2 := by
  classical
  obtain ⟨f,spans⟩ := QuadraticColumnProtocol.basis S
  let C (i : Fin S.rank) := S.col (f i)
  have cover : span ℝ (Set.range (moments S).col) ≤ LinearMap.range (tensor C) := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨a,ha⟩ := spans y
    refine ⟨(fun i j ↦ a i*a j : Matrix (Fin S.rank) (Fin S.rank) ℝ),?_⟩
    funext p
    change (∑ i,∑ j,(a i*a j)*(C i p.1*C j p.2))=S p.1 y*S p.2 y
    have h (x : X) : S x y=∑ i,a i*C i x := (congrFun ha x).symm
    rw [h,h,sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [Matrix.rank_eq_finrank_span_cols]
  apply (Submodule.finrank_mono cover).trans (LinearMap.finrank_range_le (tensor C) |>.trans_eq ?_)
  change Module.finrank ℝ (Fin S.rank → Fin S.rank → ℝ)=S.rank^2
  simp [Module.finrank_pi_fintype,pow_two]

end LogRank.MomentRatioStructure
