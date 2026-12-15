import proofs.LogRank.ProjectiveMomentTradeoff
import proofs.LogRank.MomentRatioCorners

/-! A simultaneous quadratic-rank bound and the resulting ordinary-rank
floor for any hard submatrix selected by the ratio protocol. -/

namespace LogRank.QuadraticGrowthTradeoff

open Matrix Finset BilinearSignDimension HigherSignMoments NormalizedSignMoments

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The same symmetric-square bound applies when there is an empty axis. -/
theorem sum (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) :
    (moments S).rank+(moments S.transpose).rank≤1+S.rank+S.rank.choose 2 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty =>
    have x := (moments S).rank_le_card_height
    have y := (moments S.transpose).rank_le_card_width
    simp at x y
    simp [x,y]
  | inr ne =>
    cases isEmpty_or_nonempty Y with
    | inl empty =>
      have x := (moments S).rank_le_card_width
      have y := (moments S.transpose).rank_le_card_height
      simp at x y
      simp [x,y]
    | inr nonempty =>
      let x₀ := Classical.choice ne
      let y₀ := Classical.choice nonempty
      have q := ProjectiveMomentTradeoff.bound S x₀ y₀ sg 2 (by decide)
      have rank_pos := MomentRatioStructure.positive S sg
      have a := (degree_rank S x₀ sg 2).symm.trans (degree_two S x₀ sg)
      have st (y : Y) (x : X) : (S.transpose y x)^2=1 := sg x y
      have b := (degree_rank S.transpose y₀ st 2).symm.trans (degree_two S.transpose y₀ st)
      rw [a,b,show S.rank-1+2-1=S.rank by omega] at q
      omega

/-- Simultaneous K-fold quadratic growth forces the sign rank to reach 4K. -/
theorem rank_floor (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (K : ℕ)
    (left : K*S.rank<(moments S).rank) (right : K*S.rank<(moments S.transpose).rank) : 4*K≤S.rank := by
  have cap := sum S sg
  have ident (r : ℕ) : 2*r.choose 2+2*r=r*(r+1) := by
    induction r with
    | zero => decide
    | succ j ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      nlinarith
  by_contra small
  have less : S.rank<4*K := Nat.lt_of_not_ge small
  have le := Nat.mul_le_mul_left S.rank (Nat.succ_le_of_lt less)
  nlinarith [ident S.rank]

end LogRank.QuadraticGrowthTradeoff
