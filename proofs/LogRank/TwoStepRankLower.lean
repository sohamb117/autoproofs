import proofs.LogRank.TwoStepLookup

namespace LogRank.TwoStepLookup

open Matrix LogRank.XorCoverProtocol

private theorem readBit_injective (K : Type*) [Field K] :
    Function.Injective (CodedLookup.readBit K) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [CodedLookup.readBit]

/-- A fully realized second lookup position distinguishes every column codeword.
Consequently, its surviving matrix has at least the binary logarithm of the
number of codewords as rank, over every field. -/
theorem column_count_le_rank {I J Q R V : Type*} [Fintype R] [Fintype J] [Fintype V]
    (K : Type*) [Field K] (a : I → Row R) (b : V → Row Q) (A : Finset (Alice I J Q))
    (j : J) (hits : ∀ q : Q, ∃ x ∈ A, x.2 j = q) (h : ℕ) (hh : 0<h)
    (hb : ShortSumInjective b h) : Fintype.card V ≤ 2^(restricted K a b A).rank := by
  classical
  let M := restricted K a b A
  let D : Matrix A V K := M.submatrix id (fun v ↦ .inr (j,v))
  have bit (x : A) (v : V) : D x v = CodedLookup.readBit K (b v (x.val.2 j)) := rfl
  have hd (x : A) (v : V) : D x v = 0 ∨ D x v = 1 := by
    rw [bit]
    by_cases z : b v (x.val.2 j) = 0 <;> simp [CodedLookup.readBit,z]
  have hi : Function.Injective D.col := by
    intro u v e
    have words : b u = b v := by
      funext q
      obtain ⟨x,hx,eqx⟩ := hits q
      have ev : D ⟨x,hx⟩ u = D ⟨x,hx⟩ v := congrFun e ⟨x,hx⟩
      rw [bit,bit,eqx] at ev
      exact readBit_injective K ev
    have singleton := hb {u} {v} (by simpa using hh) (by simpa using hh) (by simpa using words)
    simpa using singleton
  have leRank : D.rank ≤ M.rank := by
    rw [D.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨v,rfl⟩
    exact ⟨.inr (j,v),rfl⟩
  exact (ProfileProtocol.card_columns hd hi).trans (Nat.pow_le_pow_right (by decide) leRank)

end LogRank.TwoStepLookup
