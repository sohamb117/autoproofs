import proofs.LogRank.ResidualCoverDescent
import proofs.LogRank.ResidualMean
import proofs.LogRank.SparseBasisZeroCorner

/-! A positive rectangle count may exceed the desired output color by
a sparse nonnegative integer matrix. A large zero rectangle of this
residual produces a dense exact disjoint cover. -/

namespace LogRank.SparseResidualCover

open Matrix Finset BasisErrorPatterns UniversalCompletion RankCutProtocol

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

def exponent (h k : ℕ) := ResidualCoverProtocol.coverBits h+h*k+4

omit [Fintype X] [Fintype Y] in
/-- Turn any zero rectangle of the residual into an exact terminal
protocol. This statement has no rank or average assumption. -/
theorem on_zero (M R : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (ref : Y→ℤ) (bit : ∀ y,ref y=0 ∨ ref y=1)
    (A : I→X→Bool) (D : I→Y→Bool)
    (eqn : ∀ x y,((SignedPivot.hits A D x y).card:ℤ)-(if M x y=ref y then 0 else 1)=R x y)
    (h : ℕ) (labels : Fintype.card I+1≤2^h) (L : Finset X) (Q : Finset Y)
    (zero : ∀ x∈L,∀ y∈Q,R x y=0) : Works M L Q (ResidualCoverProtocol.coverBits h) := by
  classical
  apply ResidualCoverProtocol.from_reference (sectionMatrix M L Q) (fun x y ↦ binary x.val y.val)
    (fun y ↦ ref y.val) (fun y ↦ bit y.val) (fun j x ↦ A j x.val) (fun j y ↦ D j y.val) _ h labels
  intro x y
  have e := eqn x.val y.val
  rw [zero x.val x.property y.val y.property] at e
  exact sub_eq_zero.mp e

/-- Small average residual entries give a large exact monochromatic
rectangle even when many errors can occur on a single input. -/
theorem monochrome [Nonempty X] (M R : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (ref : Y→ℤ) (bit : ∀ y,ref y=0 ∨ ref y=1)
    (A : I→X→Bool) (D : I→Y→Bool)
    (eqn : ∀ x y,((SignedPivot.hits A D x y).card:ℤ)-(if M x y=ref y then 0 else 1)=R x y)
    (s k a d h : ℕ) (pos : 0<d) (sparse : 8*a≤d) (nonneg : ∀ x y,0≤R x y)
    (rank : (R.map (Int.castRingHom ℝ)).rank≤s)
    (mean : d*(∑ x,∑ y,(R x y).toNat)≤a*(Fintype.card X*Fintype.card Y))
    (budget : 8*a*s≤(k+1)*d) (labels : Fintype.card I+1≤2^h) (bits : s+1≤2^h) :
    ResidualCoverDescent.Mono M (2^(exponent h k)) := by
  obtain ⟨L,Q,rows,cols,zero⟩ := SparseBasisZeroCorner.mass_corner R s k a d pos sparse nonneg rank mean budget
  have work := on_zero M R binary ref bit A D eqn h labels L Q zero
  obtain ⟨U,_,V,_,v,mono,large⟩ := DensePrimeTerminal.monochrome_of_works M L Q _ work
  have volume := (SparseBasisZeroCorner.choose_le_pow s k).trans (Nat.pow_le_pow_left bits k)
  rw [←pow_mul] at volume
  refine ⟨U,V,v,mono,(Nat.mul_le_mul rows cols).trans ?_⟩
  calc
    _ = (4*(s+k).choose k*4)*(L.card*Q.card) := by ring
    _ ≤ (4*2^(h*k)*4)*(2^(ResidualCoverProtocol.coverBits h)*(U.card*V.card)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 4 volume)) large
    _ = _ := by rw [exponent,pow_add,pow_add]; ring

end LogRank.SparseResidualCover
