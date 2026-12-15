import proofs.LogRank.SparseErrorProtocol

/-! A signed rectangle sum can be made positive on a large submatrix
by finding a zero rectangle of its negative-count matrix. Average
negative overlap and the real rank of that count are separate parameters. -/

namespace LogRank.SignedNegativeCorners

open Finset Matrix SignedPivot

variable {I X Y : Type*} [Fintype I]

def part (R : I→X→Bool) (neg : I→Bool) (pol : Bool) (i : I) (x : X) : Bool :=
  (neg i==pol) && R i x

def negative (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) : Matrix X Y ℤ :=
  fun x y ↦ (hits (part R neg true) C x y).card

theorem difference (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (x : X) (y : Y) :
    ((hits (part R neg false) C x y).card:ℤ)-value R C neg x y=negative R C neg x y := by
  classical
  unfold negative hits value
  simp only [←Finset.sum_boole (α:=ℤ),←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases h : neg i <;> cases u : R i x <;> cases v : C i y <;> simp [part,flag,h,u,v]

variable [Fintype X] [Fintype Y]

/-- Average negative multiplicity is combined with the actual rank of
the negative-count table. On the zero rectangle the original positive
terms already form a disjoint cover. -/
theorem monochrome [Nonempty X] (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool)
    (binary : ∀ x y,value R C neg x y=0 ∨ value R C neg x y=1)
    (u k a d h : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (rank : ((negative R C neg).map (Int.castRingHom ℝ)).rank≤u)
    (mean : d*(∑ x,∑ y,(negative R C neg x y).toNat)≤a*(Fintype.card X*Fintype.card Y))
    (budget : 8*a*u≤(k+1)*d) (labels : Fintype.card I+1≤2^h) (bits : u+1≤2^h) :
    ResidualCoverDescent.Mono (value R C neg) (2^(SparseResidualCover.exponent h k)) := by
  apply SparseResidualCover.monochrome (value R C neg) (negative R C neg) binary (fun _ ↦ 0) (fun _ ↦ Or.inl rfl)
    (part R neg false) C _ u k a d h pos sparse (fun _ _ ↦ Int.natCast_nonneg _) rank mean budget labels bits
  intro x y
  have eqn := difference R C neg x y
  rcases binary x y with e|e <;> simp [e] at eqn ⊢ <;> exact eqn

/-- Only the fraction of inputs touched by a negative term enters
this condition. Their multiplicity on these inputs may be arbitrary. -/
theorem support_monochrome (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool)
    (binary : ∀ x y,value R C neg x y=0 ∨ value R C neg x y=1)
    (u k a d h : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (rank : ((negative R C neg).map (Int.castRingHom ℝ)).rank≤u)
    (rarity : d*(∑ x,SparsePivotDescent.degree ((negative R C neg).map (Int.castRingHom ℝ)) x)≤
      a*(Fintype.card X*Fintype.card Y))
    (budget : 16*a*u≤k*d) (labels : Fintype.card I+1≤2^h) :
    ResidualCoverDescent.Mono (value R C neg) (2^(SparseErrorProtocol.exponent h k)) := by
  apply SparseErrorProtocol.monochrome (value R C neg) binary (fun _ ↦ 0) (fun _ ↦ Or.inl rfl)
    (part R neg false) C ((negative R C neg).map (Int.castRingHom ℝ)) _ a d u k h pos sparse rarity rank budget labels
  intro x y miss
  change (negative R C neg x y:ℝ)=0 at miss
  have zero : negative R C neg x y=0 := by exact_mod_cast miss
  have eqn := sub_eq_zero.mp ((difference R C neg x y).trans zero)
  rcases binary x y with e|e <;> simp [e] at eqn ⊢ <;> exact eqn

end LogRank.SignedNegativeCorners
