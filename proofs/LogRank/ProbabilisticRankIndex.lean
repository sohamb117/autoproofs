import proofs.LogRank.ProbabilisticRankRows
import proofs.LogRank.RankWidthIncidence

/-! The index table forces high probabilistic rank in exactly the regime
in which exact row labels become short. -/

namespace LogRank.ProbabilisticRankIndex

open Finset Matrix

variable {Y J : Type*} [Fintype Y] [DecidableEq Y] [Fintype J] [Nonempty J]

theorem count (K : Type*) [Field K] [DecidableEq K] (B : J→Matrix (Y→Bool) Y K)
    (a den t e : ℕ) (positive : 0<den) (expected : 2*a*Fintype.card Y≤(e+1)*den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ (if x y then (1:K) else 0)≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) :
    2^(Fintype.card Y)≤2*(2^t*ProbabilisticRankRows.weight (Fintype.card Y) e) := by
  let M : Matrix (Y→Bool) Y K := fun x y ↦ if x y then 1 else 0
  have binary (x y) : M x y=0 ∨ M x y=1 := by cases h:x y <;> simp [M,h]
  have distinct : Function.Injective M.row := by
    intro x z same
    funext y
    have h := congrFun same y
    change (if x y then (1:K) else 0)=(if z y then 1 else 0) at h
    cases hx:x y <;> cases hz:z y <;> simp_all
  simpa only [Fintype.card_fun,Fintype.card_bool] using
    ProbabilisticRankRows.injective_rows M B a den t e binary distinct positive expected pointwise rankB

theorem rare (K : Type*) [Field K] [DecidableEq K] (B : J→Matrix (Y→Bool) Y K)
    (a den t : ℕ) (positive : 0<den) (expected : 2*a*Fintype.card Y≤den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ (if x y then (1:K) else 0)≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) : Fintype.card Y≤t+1 := by
  have many := count K B a den t 0 positive (by simpa using expected) pointwise rankB
  have powers : 2^(Fintype.card Y)≤(2:ℕ)^(t+1) := by
    simpa [ProbabilisticRankRows.weight,pow_succ,Nat.mul_comm] using many
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powers

end LogRank.ProbabilisticRankIndex
