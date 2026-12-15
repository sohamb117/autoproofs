import proofs.LogRank.CubeMomentSharpness
import proofs.LogRank.DenseArbitraryPrimeWitness

/-! A tensor product of coordinate lookup with its transpose has high
quadratic product rank in both orientations. -/

namespace LogRank.CrossedCubeMoments

open Matrix BilinearSignDimension CubeMomentSharpness
open scoped Kronecker

noncomputable section

variable {X Y U V K : Type*}

def rowProducts [Mul K] (A : Matrix X Y K) : Matrix (X×X) Y K :=
  fun i y ↦ A i.1 y * A i.2 y

/-- Pairing the two row labels of a Kronecker product is equivalent to
forming row products independently in each tensor factor. -/
theorem tensor_products [Field K] [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A : Matrix X Y K) (B : Matrix U V K) :
    (rowProducts (A ⊗ₖ B)).rank = (rowProducts A).rank * (rowProducts B).rank := by
  let e := Equiv.prodProdProdComm X U X U
  let N := rowProducts A ⊗ₖ rowProducts B
  have id : rowProducts (A ⊗ₖ B) = N.submatrix e (Equiv.refl (Y×V)) := by
    ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨y,z⟩
    change (A a y*B b z)*(A c y*B d z) = (A a y*A c y)*(B b z*B d z)
    ring
  rw [id,N.rank_submatrix, DenseArbitraryPrimeWitness.rank_kronecker]

theorem tensor_moments [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A : Matrix X Y ℝ) (B : Matrix U V ℝ) :
    (moments (A ⊗ₖ B)).rank = (moments A).rank * (moments B).rank := tensor_products A B

/-- Fixing one of the two word labels to the all-positive word recovers
the full transpose lookup table as a submatrix of its product table. -/
theorem transpose_moments (I : Type*) [Fintype I] [DecidableEq I] :
    (moments (cube I).transpose).rank = Fintype.card I := by
  let f (x : I → Bool) := (x, fun _ : I ↦ false)
  have select : (moments (cube I).transpose).submatrix f id = (cube I).transpose := by
    ext x j
    change sign (x j)*sign false = sign (x j)
    simp [sign]
  have lower := IntegerRankReduction.submatrix_le (moments (cube I).transpose) f id
  rw [select,Matrix.rank_transpose,CubeMomentSharpness.rank] at lower
  exact le_antisymm (Matrix.rank_le_card_width _) lower

def crossed (I : Type*) := cube I ⊗ₖ (cube I).transpose

theorem signs (I : Type*) (x : I × (I → Bool)) (y : (I → Bool) × I) :
    (crossed I x y)^2 = 1 := by
  change (cube I x.1 y.1 * cube I y.2 x.2)^2 = 1
  rw [mul_pow,CubeMomentSharpness.signs,CubeMomentSharpness.signs,mul_one]

/-- The ordinary rank is quadratic in the number of coordinate labels.
Both quadratic product ranks are cubic in that parameter. -/
theorem ranks (n : ℕ) (positive : 0<n) :
    (crossed (Fin n)).rank=n^2 ∧
    (moments (crossed (Fin n))).rank=n*(1+n.choose 2) ∧
    (moments (crossed (Fin n)).transpose).rank=n*(1+n.choose 2) := by
  let A := cube (Fin n)
  have sharp := CubeMomentSharpness.sharpness n positive
  have linear : A.rank=n := sharp.2.1
  have products : (moments A).rank=1+n.choose 2 := sharp.2.2
  have trans : (moments A.transpose).rank=n := by simpa only [Fintype.card_fin] using transpose_moments (Fin n)
  constructor
  · change (A ⊗ₖ A.transpose).rank=n^2
    rw [DenseArbitraryPrimeWitness.rank_kronecker, Matrix.rank_transpose,linear,pow_two]
  constructor
  · change (moments (A ⊗ₖ A.transpose)).rank=_
    rw [tensor_moments,products,trans,Nat.mul_comm]
  · change (moments (A.transpose ⊗ₖ A)).rank=_
    rw [tensor_moments,products,trans]

/-- Both orientations have product-rank excess n·choose(n−1,2). -/
theorem excess (n : ℕ) (positive : 0<n) :
    (moments (crossed (Fin n))).rank - (crossed (Fin n)).rank = n*(n-1).choose 2 ∧
    (moments (crossed (Fin n)).transpose).rank - (crossed (Fin n)).rank = n*(n-1).choose 2 := by
  obtain ⟨linear,l,r⟩ := ranks n positive
  have cubeRank := CubeMomentSharpness.sharpness n positive
  have gap := CubeMomentSharpness.moment_excess n positive
  rw [cubeRank.2.2,cubeRank.2.1] at gap
  simp only [linear,l,r,pow_two,←Nat.mul_sub,gap,and_self]

private theorem twice_choose (k : ℕ) : 2*(k+2).choose 2 = (k+2)*(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

/-- Explicit Ω(r^(3/2)) lower bound, with r=n². -/
theorem cubic_lower (n : ℕ) (large : 6≤n) :
    n^3 ≤ 4*((moments (crossed (Fin n))).rank - (crossed (Fin n)).rank) ∧
    n^3 ≤ 4*((moments (crossed (Fin n)).transpose).rank - (crossed (Fin n)).rank) := by
  obtain ⟨l,r⟩ := excess n (by omega)
  rw [l,r,and_self]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [show 6+k-1 = 5+k by omega]
  have count : 2*(5+k).choose 2 = (5+k)*(4+k) := by
    have eqn := twice_choose (k+3)
    rw [show k+3+2=5+k by omega,show k+3+1=4+k by omega] at eqn
    exact eqn
  have sq : (6+k)^2 ≤ 2*((5+k)*(4+k)) := by nlinarith [Nat.zero_le (k^2)]
  calc
    (6+k)^3 = (6+k)*(6+k)^2 := by ring
    _ ≤ (6+k)*(2*((5+k)*(4+k))) := Nat.mul_le_mul_left _ sq
    _ = 4*((6+k)*(5+k).choose 2) := by rw [←count]; ring

end
end LogRank.CrossedCubeMoments
