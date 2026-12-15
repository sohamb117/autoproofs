import proofs.LogRank.CrossedCubeProtocol
import proofs.LogRank.ComplementaryRanks
import proofs.LogRank.ZeroBorderRank

/-! Exact public-output deterministic communication of crossed lookup
on a power-of-two address set. Both colours have rank one more than the
sign rank, hence require separate leaves of the protocol. -/

namespace LogRank.CrossedExactProtocol

open Matrix UniversalCompletion CrossedCubeProtocol CrossedCubeMoments CubeMomentSharpness

noncomputable section

def colour (I : Type*) (z : ℤ) : Matrix (I × (I → Bool)) ((I → Bool) × I) ℤ :=
  fun x y ↦ if bit I x y = z then 1 else 0

/-- Each Boolean output indicator has real rank n²+1. -/
theorem real_rank (n : ℕ) (hn : 0<n) (z : ℤ) (hz : z=0 ∨ z=1) :
    ((colour (Fin n) z).map (Int.castRingHom ℝ)).rank = n^2+1 := by
  let I := Fin n
  let i : I := ⟨0,hn⟩
  let S := crossed I
  let a (b : Bool) : I × (I → Bool) := (i, fun _ ↦ b)
  let t (b : Bool) : (I → Bool) × I := (fun _ ↦ b,i)
  have nr (y : (I → Bool) × I) : S (a true) y = -S (a false) y := by
    change sign (y.1 i)*sign true = -(sign (y.1 i)*sign false)
    simp [sign]
  have nc (x : I × (I → Bool)) : S x (t true) = -S x (t false) := by
    change sign true*sign (x.2 i) = -(sign false*sign (x.2 i))
    cases x.2 i <;> norm_num [sign]
  let b : ℝ := if z=0 then 1/2 else -(1/2)
  have nz : b ≠ 0 := by unfold b; split <;> norm_num
  let C := (colour I z).map (Int.castRingHom ℝ)
  have relation (x : I × (I → Bool)) (y : (I → Bool) × I) :
      C x y = 1/2 + b*S x y := by
    change (((if bit I x y = z then 1 else 0 : ℤ) : ℝ)) = 1/2 + b*(sign (y.1 x.1)*sign (x.2 y.2))
    rcases hz with rfl|rfl <;>
      cases u : y.1 x.1 <;> cases v : x.2 y.2 <;> norm_num [bit,b,u,v,sign]
  exact (ComplementaryRanks.affine S C (a false) (a true) (t false) (t true) nr nc
    (1/2) b (by norm_num) nz relation).trans (congrArg (·+1) (CrossedCubeMoments.ranks n hn).1)

/-- The rational ranks used by the two-colour leaf bound coincide with
the real ranks, since the matrices have integer entries. -/
theorem rational_rank (n : ℕ) (hn : 0<n) (z : ℤ) (hz : z=0 ∨ z=1) :
    ((colour (Fin n) z).map (Int.castRingHom ℚ)).rank = n^2+1 := by
  let M := colour (Fin n) z
  exact (le_antisymm (IntegerRankReduction.cast_rank_le M ℚ ℝ)
    (IntegerRankReduction.cast_rank_le M ℝ ℚ)).trans (real_rank n hn z hz)

/-- The two-colour leaf count applies to the ordinary real ranks of
both output matrices of any binary function. -/
theorem real_leaf_bound {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (p : Protocol X Y)
    (correct : ∀ x y, p.eval x y = M x y) :
    (M.map (Int.castRingHom ℝ)).rank + ((ZeroBorderRank.complement M).map (Int.castRingHom ℝ)).rank ≤ 2^p.cost := by
  let C := ZeroBorderRank.complement M
  have zero : ResidueProtocol.indicator p 0 = C.map (Int.castRingHom ℚ) := by
    ext x y
    rcases binary x y with h|h <;> simp [ResidueProtocol.indicator,correct,C,ZeroBorderRank.complement,h]
  have one : ResidueProtocol.indicator p 1 = M.map (Int.castRingHom ℚ) := by
    ext x y
    rcases binary x y with h|h <;> simp [ResidueProtocol.indicator,correct,h]
  have bound := ResidueProtocol.two_colour_rank_bound p
  rw [zero,one,Nat.add_comm] at bound
  exact (Nat.add_le_add (IntegerRankReduction.cast_rank_le M ℝ ℚ)
    (IntegerRankReduction.cast_rank_le C ℝ ℚ)).trans bound

private theorem cost_of_capacity (d t : ℕ) (bound : 2*((2^d)^2+1) ≤ 2^t) : 2*d+2 ≤ t := by
  by_contra! cheap
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 2*d+1 by omega)
  rw [pow_succ, Nat.mul_comm 2 d, pow_mul] at cap
  omega

theorem lower_of_equal_ranks {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (d : ℕ)
    (ones : (M.map (Int.castRingHom ℝ)).rank = (2^d)^2+1)
    (zeros : ((ZeroBorderRank.complement M).map (Int.castRingHom ℝ)).rank = (2^d)^2+1)
    (p : Protocol X Y) (correct : ∀ x y, p.eval x y = M x y) : 2*d+2 ≤ p.cost := by
  apply cost_of_capacity
  simpa only [ones,zeros,two_mul] using real_leaf_bound M binary p correct

/-- Counting each leaf by its announced value gives two separate rank
contributions, even on a singleton address set. -/
theorem leaves (n : ℕ) (hn : 0<n)
    (p : Protocol (Fin n × (Fin n → Bool)) ((Fin n → Bool) × Fin n))
    (correct : ∀ x y,p.eval x y = bit (Fin n) x y) :
    2*(n^2+1) ≤ 2^p.cost := by
  have indicator (z : ℤ) : ResidueProtocol.indicator p z = (colour (Fin n) z).map (Int.castRingHom ℚ) := by
    ext x y
    simp [ResidueProtocol.indicator,colour,correct]
  have bound := ResidueProtocol.two_colour_rank_bound p
  rw [indicator,indicator,rational_rank n hn 0 (Or.inl rfl),rational_rank n hn 1 (Or.inr rfl)] at bound
  simpa only [two_mul] using bound

theorem lower (d : ℕ) (p : Protocol (Fin (2^d) × (Fin (2^d) → Bool)) ((Fin (2^d) → Bool) × Fin (2^d)))
    (correct : ∀ x y,p.eval x y = bit (Fin (2^d)) x y) : 2*d+2 ≤ p.cost := by
  exact cost_of_capacity d p.cost (leaves (2^d) (Nat.two_pow_pos d) p correct)

/-- An attaining protocol and a universal lower bound. -/
theorem optimal (d : ℕ) :
    (∃ p : Protocol (Fin (2^d) × (Fin (2^d) → Bool)) ((Fin (2^d) → Bool) × Fin (2^d)),
      p.cost = 2*d+2 ∧ ∀ x y, p.eval x y = bit (Fin (2^d)) x y) ∧
    (∀ p : Protocol (Fin (2^d) × (Fin (2^d) → Bool)) ((Fin (2^d) → Bool) × Fin (2^d)),
      (∀ x y, p.eval x y = bit (Fin (2^d)) x y) → 2*d+2 ≤ p.cost) := by
  obtain ⟨p,cost,ok⟩ := CrossedCubeProtocol.protocol (Fin (2^d)) d (by simp)
  exact ⟨⟨p,le_antisymm cost (lower d p ok),ok⟩,lower d⟩

end
end LogRank.CrossedExactProtocol
