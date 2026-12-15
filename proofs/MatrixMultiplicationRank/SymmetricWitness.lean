import proofs.MatrixMultiplicationRank.ProbeIncidence

namespace SymmetricWitness
open Matrix ProbeIncidence
variable {F I T : Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype T]

/-- Alternating a first coefficient with its probe value annihilates the
middle factors of every symmetric interpolation witness. -/
theorem alternating_zero (A B C : T → TensorDefect.M I F)
    (exactness : TensorDefect.Formula A B C) (η : I → F) (hy : ∃ y, η y ≠ 0)
    (L : I → I → I → F) (d : T → F)
    (hits : ∀ t p, (∑ k, ∑ l, L p k l * C t k l) = d t * probe A η t p)
    (p q j y z : I) :
    ∑ t, d t * (probe A η t p * A t q j - probe A η t q * A t p j) * B t y z = 0 := by
  classical
  unfold TensorDefect.Formula at exactness
  have fold (p q : I) :
      ∑ t, d t * probe A η t p * A t q j * B t y z =
        if j=y then L p z q else 0 := by
    calc
      _ = ∑ k, ∑ l, L p k l * ∑ t, A t q j * B t y z * C t k l := by
        simp_rw [← hits]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        simp_rw [exactness]
        by_cases jh : j=y <;>
          simp [jh,ite_and,mul_ite,Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq']
  simp only [mul_sub,sub_mul,mul_assoc (d _) (probe _ _ _ _)]
  rw [Finset.sum_sub_distrib]
  simp only [← mul_assoc, fold]
  rw [symmetric_interpolation A B C exactness η hy L d hits p z q, sub_self]

/-- The same zero relation on a supplied active index set bounds the span
of all alternating first factors by the unused middle-factor dimension. -/
theorem alternating_rank {G U V : Type*} [Fintype G] [Fintype U] [Fintype V]
    (W : Matrix U G F) (B : Matrix G V F)
    (cancel : ∀ i j, ∑ t, W i t * B t j = 0) :
    W.rank + B.rank ≤ Fintype.card G := by
  apply Matrix.rank_add_rank_le_card_of_mul_eq_zero
  ext i j
  exact cancel i j

/-- Levi-Civita coefficients for the three-by-three alternating matrix space. -/
def epsilon : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0,0,0; 0,0,1; 0,-1,0], !![0,0,-1; 0,0,0; 1,0,0],
    !![0,1,0; -1,0,0; 0,0,0]]

abbrev Pair := Fin 3 × Fin 3

def skewKoszul : Matrix Pair Pair ℤ :=
  fun i j => ∑ k, epsilon k i.1 j.1 * epsilon k i.2 j.2

def skewInverseTwice : Matrix Pair Pair ℤ :=
  fun i j => (if i.1=i.2 ∧ j.1=j.2 then 1 else 0) -
    (if i.1=j.2 ∧ i.2=j.1 then 2 else 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- All 81 entries of an integer inverse certificate for the alternating
Koszul flattening. The inverse has denominator two. -/
theorem skew_inverse : ∀ i j, (skewInverseTwice * skewKoszul) i j =
    (if i=j then 2 else 0) := by decide

#print axioms skew_inverse
#print axioms alternating_zero
#print axioms alternating_rank
end SymmetricWitness
