import proofs.LogRank.BlockOrbitBarrier
import proofs.LogRank.BlockIndexRank
import proofs.LogRank.ZeroBorderRank
import proofs.LogRank.OptimalSignedCompletion

/-! Exact public-output cost and the growth obstruction on the same matrices. -/

namespace LogRank.BlockIndex

open Matrix LogRank.UniversalCompletion LogRank.ResidueProtocol
open scoped Pointwise

private theorem zero_word (K : Type*) [Zero K] [One K] (b n : ℕ) (i : Fin b)
    (y : Input b n) : family K b n (i,.inl (fun _ ↦ false)) y = 0 := by
  rcases y with ⟨j,t⟩
  cases t <;> simp [family,localEntry,bit]

/-- The ranks of the two output indicators determine the exact public-output
depth, including the cost when the number of indexed positions is a power of two. -/
theorem exact_protocol_cost (b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    (∃ p : Protocol (Input b n) (Input b n), p.cost = (b*n).log2+3 ∧
      ∀ x y, p.eval x y = family ℤ b n x y) ∧
    (∀ p : Protocol (Input b n) (Input b n), (∀ x y, p.eval x y = family ℤ b n x y) →
      (b*n).log2+3 ≤ p.cost) := by
  let M := family ℚ b n
  let x₀ : Input b n := (⟨0,hb⟩,.inl (fun _ ↦ false))
  have hr (y) : M x₀ y = 0 := zero_word ℚ b n _ y
  have hc (x) : M x x₀ = 0 := by
    have h := congrArg (fun A : Matrix (Input b n) (Input b n) ℚ ↦ A x x₀) (symmetric ℚ b n)
    exact h.symm.trans (hr x)
  have low (p : Protocol (Input b n) (Input b n)) (hp : ∀ x y, p.eval x y = family ℤ b n x y) :
      (b*n).log2+3 ≤ p.cost := by
    have eo : indicator p 1 = M := by
      ext x y
      have hcast := congrArg (fun A : Matrix (Input b n) (Input b n) ℚ ↦ A x y) (cast_family ℚ b n)
      change (family ℤ b n x y : ℚ) = M x y at hcast
      rcases binary b n x y with h|h <;> simp [indicator,hp,← hcast,h]
    have ez : indicator p 0 = LogRank.ZeroBorderRank.complement M := by
      ext x y
      have hcast := congrArg (fun A : Matrix (Input b n) (Input b n) ℚ ↦ A x y) (cast_family ℚ b n)
      change (family ℤ b n x y : ℚ) = M x y at hcast
      rcases binary b n x y with h|h <;>
        simp [indicator,hp,LogRank.ZeroBorderRank.complement,← hcast,h]
    have bound := two_colour_rank_bound p
    rw [eo,ez,LogRank.ZeroBorderRank.complement_rank M x₀ x₀ hr hc] at bound
    change (family ℚ b n).rank + 1 + (family ℚ b n).rank ≤ 2^p.cost at bound
    rw [family_rank] at bound
    have hb₀ : 2^(b*n).log2 ≤ b*n := Nat.log2_self_le (Nat.mul_pos hb hn).ne'
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show p.cost ≤ (b*n).log2+2 by omega)
    rw [pow_succ,pow_succ] at le
    nlinarith
  refine ⟨?_,low⟩
  obtain ⟨p,hp,ep⟩ := short_protocol b n ((b*n).log2+1) Nat.lt_log2_self
  exact ⟨p, le_antisymm (by omega) (low p ep), ep⟩

/-- The positive decomposition in unsigned_factor has optimal length even
when negative rectangles are allowed. -/
theorem optimal_signed_length {T : Type*} [Fintype T] (b n : ℕ)
    (L : Matrix (Input b n) T ℤ) (R : Matrix T (Input b n) ℤ) (sgn : T → Bool)
    (h : family ℤ b n = L * LogRank.OptimalSignedCompletion.signedRows sgn R) :
    2*b*n ≤ Fintype.card T := by
  have hi := LogRank.OptimalSignedCompletion.signed_factor_lower ℚ (family ℤ b n) L R sgn h
  rwa [cast_family, family_rank] at hi

/-- The squared value certified by the global sumset estimate can exceed
any fixed multiple of the real rank. In the same family the actual cost
is logarithmic in the rank. -/
theorem rank_scaled_barrier (m t k l : ℕ) (ht : 0 < t)
    (hl : (family ℝ (2*2^m) (2*((m+1)*2^m))).rank+1 ≤ 2^l)
    (hk : let A := orbit (2*2^m) (2*((m+1)*2^m)) t
          (A+A).card ≤ 2^k * A.card) :
    (m+1)*(family ℝ (2*2^m) (2*((m+1)*2^m))).rank ≤ 8*(12*k+l*t+4)^2 := by
  rw [family_rank] at hl ⊢
  have lmin : m+1 ≤ l := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have hd : 0 < 2*((m+1)*2^m) := by positivity
    have small := Nat.le_mul_of_pos_right (2*(2*2^m)) hd
    rw [pow_succ]
    nlinarith
  have low := rectangular_barrier m t k l ht lmin hk
  calc (m+1)*(2*(2*2^m)*(2*((m+1)*2^m))) = 8*((m+1)*2^m)^2 := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)

/-- For any proposed square-root constant c, choose m ≥ 8*c². Every
admissible parameter choice in the earlier sumset certificate exceeds
c times the square root of the real rank of this matrix. -/
theorem arbitrary_constant_loss (c m t k l : ℕ) (hm : 8*c^2 ≤ m) (ht : 0 < t)
    (hl : (family ℝ (2*2^m) (2*((m+1)*2^m))).rank+1 ≤ 2^l)
    (hk : let A := orbit (2*2^m) (2*((m+1)*2^m)) t
          (A+A).card ≤ 2^k * A.card) :
    c^2*(family ℝ (2*2^m) (2*((m+1)*2^m))).rank < (12*k+l*t+4)^2 := by
  let r := (family ℝ (2*2^m) (2*((m+1)*2^m))).rank
  have hr : 0 < r := by dsimp [r]; rw [family_rank]; positivity
  have bigger : (8*c^2)*r < (m+1)*r := Nat.mul_lt_mul_of_pos_right (by omega) hr
  have bound := rank_scaled_barrier m t k l ht hl hk
  change (m+1)*r ≤ 8*(12*k+l*t+4)^2 at bound
  have e := bigger.trans_le bound
  rw [Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_left e

end LogRank.BlockIndex
