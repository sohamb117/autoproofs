import proofs.LogRank.DensePrimeDescent

/-! Once adaptive prime corners have been converted into dense real-rank
corners, a single-field protocol avoids communicating a trial index at
each intermediate modular rank drop. -/

namespace LogRank.DensePrimeRealProtocol

open Matrix RankCutProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a q w d : ℕ) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corners : DensePrimeProtocol.Corners M (2^a) q w) :
    let A := a*(q*((2*q*d)*d+1))+w+1
    ∃ p : Protocol X Y, p.cost ≤ (2*(A+d+1))*((4*q)*(d+1))+2 ∧ ∀ x y,p.eval x y=M x y := by
  let A := a*(q*((2*q*d)*d+1))+w+1
  let F := fun _ : Unit ↦ ℝ
  have realCorners : DenseFieldCorners.Corners F M (2^A) (2*q) 1 := by
    intro P Q high
    have limit : rk ℝ M P Q ≤ 2^d := (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ))
      Subtype.val Subtype.val).trans ((Nat.le_succ _).trans rank)
    obtain ⟨L,hL,S,hS,den,low⟩ := DensePrimeDescent.prime_real_corner M binary (2^a) q d w (by positivity) hq
      corners P Q limit (high ())
    refine ⟨L,hL,S,hS,?_,(),low⟩
    have e : ((2:ℕ)^a)^(q*((2*q*d)*d+1))*2^(w+1)=2^A := by
      rw [← pow_mul,← pow_add]
      congr 1
    simpa only [e] using den
  have work := DenseFieldCorners.real_rank_protocol F M binary A (2*q) 1 d (by omega) rank realCorners
  simpa only [Fintype.card_unit,one_mul,show 2*(2*q)=4*q by omega] using work

end LogRank.DensePrimeRealProtocol
