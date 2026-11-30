import proofs.LogRank.ModularRankDeficit
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Nat.GCD.BigOperators

/-! The prime rank deficits of one binary square minor share a single
determinant bound. A prime with a large rank loss consumes a corresponding
fraction of this bound. -/

namespace LogRank.DensePrimePacking

open Matrix

/-- The factors contributed by distinct primes multiply before division. -/
theorem prime_product_dvd (E : Finset ℕ) (e : ℕ → ℕ) (m : ℕ)
    (prime : ∀ p ∈ E, p.Prime) (divides : ∀ p ∈ E, p^(e p) ∣ m) :
    (∏ p ∈ E, p^(e p)) ∣ m := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert p E fresh ih =>
    have qp : p.Prime := prime p (Finset.mem_insert_self ..)
    have cop : (p^(e p)).Coprime (∏ q ∈ E, q^(e q)) := Nat.coprime_prod_right_iff.mpr (fun q hq ↦
      Nat.coprime_pow_primes _ _ qp (prime q (Finset.mem_insert_of_mem hq))
        (fun eqn ↦ fresh (eqn ▸ hq)))
    rw [Finset.prod_insert fresh]
    exact cop.mul_dvd_of_dvd_of_dvd (divides p (Finset.mem_insert_self ..))
      (ih (fun q hq ↦ prime q (Finset.mem_insert_of_mem hq)) (fun q hq ↦ divides q (Finset.mem_insert_of_mem hq)))

/-- The Leibniz determinant estimate for a binary s by s integer matrix. -/
theorem det_natAbs_le_factorial {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ)
    (binary : ∀ i j, A i j=0 ∨ A i j=1) : A.det.natAbs ≤ s.factorial := by
  have h := Matrix.det_le (A:=A) (abv:=(AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x:=1) (fun i j ↦ by
    rcases binary i j with h|h <;> simp [h])
  change |A.det| ≤ _ at h
  rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
  simpa using h

/-- All deficits together, charging at least `bits p` for every occurrence
of prime p. For a binary minor its total charge is at most d*s. -/
theorem weighted_deficit {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ)
    (binary : ∀ i j, A i j=0 ∨ A i j=1) (nonzero : A.det ≠ 0) (d : ℕ) (size : s ≤ 2^d)
    (E : Finset ℕ) (prime : ∀ p ∈ E, p.Prime) (bits : ℕ → ℕ) (weight : ∀ p ∈ E, 2^(bits p) ≤ p) :
    (∑ p ∈ E, bits p * (s-(A.map (Int.castRingHom (ZMod p))).rank)) ≤ d*s := by
  let e (p : ℕ) := s-(A.map (Int.castRingHom (ZMod p))).rank
  have div := prime_product_dvd E e A.det.natAbs prime (fun p hp ↦ ModularRankDeficit.prime_power A p (prime p hp))
  have pos : 0 < A.det.natAbs := Int.natAbs_pos.mpr nonzero
  have prod : (∏ p ∈ E, p^(e p)) ≤ A.det.natAbs := Nat.le_of_dvd pos div
  have cap : A.det.natAbs ≤ 2^(d*s) := (det_natAbs_le_factorial A binary).trans
    ((Nat.factorial_le_pow s).trans ((Nat.pow_le_pow_left size s).trans_eq (pow_mul ..).symm))
  have low : 2^(∑ p ∈ E, bits p*e p) ≤ ∏ p ∈ E, p^(e p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod'
    intro p hp
    rw [pow_mul]
    exact Nat.pow_le_pow_left (weight p hp) (e p)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (low.trans (prod.trans cap))

private theorem count_charges (E : Finset ℕ) (s g d : ℕ) (hs : 0<s) (e bits : ℕ → ℕ)
    (lose : ∀ p ∈ E, s ≤ 2*g*e p) (cap : (∑ p ∈ E, bits p*e p) ≤ d*s) :
    (∑ p ∈ E,bits p) ≤ 2*g*d := by
  have lo := Finset.sum_le_sum (s:=E) (fun p hp ↦ Nat.mul_le_mul_left (bits p) (lose p hp))
  have rearrange (p : ℕ) : bits p*(2*g*e p)=2*g*(bits p*e p) := by ring
  simp only [rearrange,← Finset.sum_mul,← Finset.mul_sum] at lo
  have bound : (∑ p ∈ E,bits p)*s ≤ (2*g*d)*s := by
    simpa only [Nat.mul_assoc] using lo.trans (Nat.mul_le_mul_left (2*g) cap)
  exact Nat.le_of_mul_le_mul_right bound hs

/-- At most 2gd primes can each lose a fraction 1/(2g) of the s
dimensions of a fixed nonsingular binary minor of order at most 2^d. -/
theorem card_of_det_ne_zero {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ)
    (binary : ∀ i j, A i j=0 ∨ A i j=1) (nonzero : A.det ≠ 0) (hs : 0<s)
    (g d : ℕ) (size : s ≤ 2^d) (E : Finset ℕ) (prime : ∀ p ∈ E, p.Prime)
    (lose : ∀ p ∈ E, s ≤ 2*g*(s-(A.map (Int.castRingHom (ZMod p))).rank)) :
    E.card ≤ 2*g*d := by
  let e (p : ℕ) := s-(A.map (Int.castRingHom (ZMod p))).rank
  have cap : (∑ p ∈ E, e p) ≤ d*s := by
    simpa [e] using weighted_deficit A binary nonzero d size E prime (fun _ ↦ 1)
      (fun p hp ↦ by simpa using (prime p hp).two_le)
  simpa using count_charges E s g d hs e (fun _ ↦ 1) lose (by simpa using cap)

/-- Square full real rank gives the required nonzero integer determinant. -/
theorem card {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ)
    (binary : ∀ i j, A i j=0 ∨ A i j=1) (full : (A.map (Int.castRingHom ℝ)).rank=s) (hs : 0<s)
    (g d : ℕ) (size : s ≤ 2^d) (E : Finset ℕ) (prime : ∀ p ∈ E, p.Prime)
    (lose : ∀ p ∈ E, s ≤ 2*g*(s-(A.map (Int.castRingHom (ZMod p))).rank)) :
    E.card ≤ 2*g*d := by
  let R := A.map (Int.castRingHom ℝ)
  have independent : LinearIndependent ℝ R.col := linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Set.finrank,← R.rank_eq_finrank_span_cols,Fintype.card_fin]; exact full.symm)
  have nz : R.det ≠ 0 := isUnit_iff_ne_zero.mp (R.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_cols_iff_isUnit.mp independent))
  have nonzero : A.det ≠ 0 := by
    intro eqn
    apply nz
    change (A.map (Int.castRingHom ℝ)).det=0
    have nzcast : (A.det : ℝ)=0 := by simp [eqn]
    simpa only [Int.cast_det] using nzcast
  exact card_of_det_ne_zero A binary nonzero hs g d size E prime lose

/-- Prime deficits of a rectangular matrix are bounded by those of any
one full-rank square minor. -/
theorem matrix_weighted {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (s : ℕ) (full : (M.map (Int.castRingHom ℝ)).rank=s)
    (d : ℕ) (size : s ≤ 2^d) (E : Finset ℕ) (prime : ∀ p ∈ E, p.Prime)
    (bits : ℕ → ℕ) (weight : ∀ p ∈ E,2^(bits p) ≤ p) :
    (∑ p ∈ E, bits p*(s-(M.map (Int.castRingHom (ZMod p))).rank)) ≤ d*s := by
  subst s
  let R := M.map (Int.castRingHom ℝ)
  obtain ⟨x,y,minor⟩ := IntegerRankReduction.full_minor R
  let A := M.submatrix x y
  have detR : (A.det : ℝ) ≠ 0 := by simpa only [Int.cast_det] using minor
  have detZ : A.det ≠ 0 := fun zero ↦ detR (by simp [zero])
  have le (p : ℕ) (hp : p ∈ E) :
      (A.map (Int.castRingHom (ZMod p))).rank ≤ (M.map (Int.castRingHom (ZMod p))).rank := by
    letI : Fact p.Prime := ⟨prime p hp⟩
    exact IntegerRankReduction.submatrix_le (M.map (Int.castRingHom (ZMod p))) x y
  apply (Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_left (bits p) (Nat.sub_le_sub_left (le p hp) R.rank)).trans
  exact weighted_deficit A (fun i j ↦ binary (x i) (y j)) detZ d size E prime bits weight

/-- Across all substantially rank-deficient primes, the sum of encoded
bit lengths is bounded. Taking `bits p = p.log2` gives more weight to
larger prime characteristics. -/
theorem matrix_charge {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (s : ℕ) (full : (M.map (Int.castRingHom ℝ)).rank=s)
    (hs : 0<s) (g d : ℕ) (size : s ≤ 2^d) (E : Finset ℕ) (prime : ∀ p ∈ E,p.Prime)
    (lose : ∀ p ∈ E, s ≤ 2*g*(s-(M.map (Int.castRingHom (ZMod p))).rank))
    (bits : ℕ → ℕ) (weight : ∀ p ∈ E, 2^(bits p) ≤ p) :
    (∑ p ∈ E,bits p) ≤ 2*g*d :=
  count_charges E s g d hs _ bits lose (matrix_weighted M binary s full d size E prime bits weight)

/-- For arbitrary rectangular binary matrices the prime bound depends on
real rank alone. -/
theorem matrix_card {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (s : ℕ) (full : (M.map (Int.castRingHom ℝ)).rank=s)
    (hs : 0<s) (g d : ℕ) (size : s ≤ 2^d) (E : Finset ℕ) (prime : ∀ p ∈ E,p.Prime)
    (lose : ∀ p ∈ E, s ≤ 2*g*(s-(M.map (Int.castRingHom (ZMod p))).rank)) :
    E.card ≤ 2*g*d := by
  simpa using matrix_charge M binary s full hs g d size E prime lose (fun _ ↦ 1)
    (fun p hp ↦ by simpa using (prime p hp).two_le)

end LogRank.DensePrimePacking
