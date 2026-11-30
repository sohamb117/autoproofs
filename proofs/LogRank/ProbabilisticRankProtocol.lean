import proofs.LogRank.ProbabilisticRankAverage
import proofs.LogRank.HammingRigidityProtocol

/-! One global family of approximants with entrywise success suffices
for deterministic rank descent on every restriction. -/

namespace LogRank.ProbabilisticRankProtocol

open Finset Matrix RankCutProtocol RankWidthDrop UniversalCompletion

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J] [Nonempty J]

theorem protocol (K : Type*) [Field K] [DecidableEq K] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (B : J→Matrix X Y K) (a den t u k d : ℕ)
    (positive : 0<den) (small : 8*a≤den) (budget : 16*a*u≤k*den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ (M x y:K)≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) (rankError : ∀ j,((M.map (Int.castRingHom K))-B j).rank≤u)
    (size : (M.map (Int.castRingHom ℝ)).rank+1≤2^d) :
    ∃ p : Protocol X Y,p.cost≤8*(k+d+3)*(d+1)+(2*t+2) ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let R := M.map (Int.castRingHom K)
  apply MinorFrequencyDescent.of_terminals_at K M binary (2*t) k d size
  intro P Q hard
  obtain ⟨j,low,dense⟩ := ProbabilisticRankAverage.select_rank R B a den t pointwise rankB P Q
  let A := sectionMatrix R P Q
  let C := sectionMatrix (B j) P Q
  have under : (A-C).rank≤u :=
    (IntegerRankReduction.submatrix_le (R-B j) (Subtype.val : P→X) (Subtype.val : Q→Y)).trans (rankError j)
  change 2*t+1<A.rank at hard
  refine Or.inr (HammingRigidityProtocol.corner A k ⟨C,a,den,?_,positive,small,?_,?_⟩)
  · change C.rank≤t at low
    omega
  · simpa only [Fintype.card_coe] using dense
  · exact (Nat.mul_le_mul_left _ under).trans budget

/-- The ranks of the target and the approximants always bound the
residual rank, even over a field different from the reals. -/
theorem of_rank (K : Type*) [Field K] [DecidableEq K] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (B : J→Matrix X Y K) (a den t k d : ℕ)
    (positive : 0<den) (small : 8*a≤den)
    (budget : 16*a*((M.map (Int.castRingHom K)).rank+t)≤k*den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ (M x y:K)≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) (size : (M.map (Int.castRingHom ℝ)).rank+1≤2^d) :
    ∃ p : Protocol X Y,p.cost≤8*(k+d+3)*(d+1)+(2*t+2) ∧ ∀ x y,p.eval x y=M x y :=
  protocol K M binary B a den t _ k d positive small budget pointwise rankB
    (fun j ↦ (HammingRigidityCorners.rank_sub_le _ _).trans (Nat.add_le_add_left (rankB j) _)) size

end LogRank.ProbabilisticRankProtocol
