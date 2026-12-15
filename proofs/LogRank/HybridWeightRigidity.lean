import proofs.LogRank.HybridMomentWeight

/-! On nonempty rectangles each tested moment rank contributes a positive
factor to the hybrid potential. Equality under restriction preserves
each of those ranks in both orientations. -/

namespace LogRank.HybridWeightRigidity

open Matrix Finset AdaptiveMomentProtocol HigherSignMoments
open RankCutProtocol (rk sectionMatrix)
open MultiplicativeFoldProtocol (signMatrix)
open HybridMomentWeight (weight)

variable {X Y U V : Type*}

/-- The consecutive ranks in each degree test agree in both orientations. -/
def SameSpectrum [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (C : Matrix U V ℝ) (S : Matrix X Y ℝ) (L : ℕ) : Prop :=
  ∀ i : Fin L, let j := i.val + 1
    (raw C j).rank = (raw S j).rank ∧
    (raw C (j+1)).rank = (raw S (j+1)).rank ∧
    (raw C.transpose j).rank = (raw S.transpose j).rank ∧
    (raw C.transpose (j+1)).rank = (raw S.transpose (j+1)).rank

private theorem factors {a b c d : ℕ} (pa : 0 < a) (pb : 0 < b)
    (ac : a ≤ c) (bd : b ≤ d) (eqn : a*b = c*d) : a = c ∧ b = d := by
  constructor
  · apply ac.eq_of_not_lt
    intro lt
    exact (Nat.mul_lt_mul_of_pos_right lt pb |>.trans_le (Nat.mul_le_mul_left c bd)).ne eqn
  · apply bd.eq_of_not_lt
    intro lt
    exact (Nat.mul_lt_mul_of_pos_left lt pa |>.trans_le (Nat.mul_le_mul_right d ac)).ne eqn

private theorem side_ranks [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Nonempty X] [Nonempty Y] [Nonempty U] [Nonempty V]
    (S : Matrix X Y ℝ) (sg : ∀ x y, (S x y)^2 = 1) (f : U → X) (g : V → Y)
    (K L : ℕ) (hK : 0 < K) (eqn : oneSide (S.submatrix f g) K L = oneSide S K L)
    (i : Fin L) : let j := i.val + 1
      (raw (S.submatrix f g) j).rank = (raw S j).rank ∧
      (raw (S.submatrix f g) (j+1)).rank = (raw S (j+1)).rank := by
  let C := S.submatrix f g
  let j := i.val + 1
  have signs (x : U) (y : V) : (C x y)^2 = 1 := sg (f x) (g y)
  have mon (n : Fin L) : level C K (n.val+1) ≤ level S K (n.val+1) :=
    level_mono S f g K (n.val+1)
  have leq : level C K j = level S K j := by
    apply (mon i).eq_of_not_lt
    intro lt
    exact (Finset.prod_lt_prod (s := univ)
      (fun (n : Fin L) _ ↦ Nat.zero_lt_one.trans_le (le_max_left 1 _ : 1 ≤ level C K (n.val+1)))
      (fun n _ ↦ mon n) ⟨i, mem_univ i, lt⟩).ne eqn
  rw [level_eq C signs, level_eq S sg] at leq
  obtain ⟨first,powers⟩ := factors (MomentRankPowers.positive C signs j)
    (pow_pos (MomentRankPowers.positive C signs (j+1)) K)
    (MomentRankPowers.restriction S f g j)
    (Nat.pow_le_pow_left (MomentRankPowers.restriction S f g (j+1)) K) leq
  exact ⟨first, Nat.pow_left_injective hK.ne' powers⟩

/-- Equal weight after taking a nonempty subrectangle forces exact equality
of ordinary rank and all moment ranks measured in the potential. -/
theorem equality (M : Matrix X Y ℤ) (K L : ℕ) (hK : 0 < K)
    {P H : Finset X} {Q T : Finset Y} (rows : H ⊆ P) (cols : T ⊆ Q)
    (hH : H.Nonempty) (hT : T.Nonempty) (same : weight M K L H T = weight M K L P Q) :
    rk ℝ M H T = rk ℝ M P Q ∧
      SameSpectrum (sectionMatrix (signMatrix M) H T) (sectionMatrix (signMatrix M) P Q) L := by
  let S := sectionMatrix (signMatrix M) P Q
  let f (x : H) : P := ⟨x.val, rows x.property⟩
  let g (y : T) : Q := ⟨y.val, cols y.property⟩
  haveI : Nonempty H := hH.to_subtype
  haveI : Nonempty T := hT.to_subtype
  haveI : Nonempty P := (hH.mono rows).to_subtype
  haveI : Nonempty Q := (hT.mono cols).to_subtype
  have sg (x : P) (y : Q) : (S x y)^2 = 1 := QuadraticColumnProtocol.entry_square M x.val y.val
  obtain ⟨meq,req⟩ := factors (mass_pos (S.submatrix f g) K L) (Nat.succ_pos (rk ℝ M H T))
    (mass_mono S f g K L) (Nat.succ_le_succ (RankWidthDrop.rank_mono (M.map (Int.castRingHom ℝ)) rows cols)) same
  obtain ⟨re,ce⟩ := factors (side_pos (S.submatrix f g) K L) (side_pos (S.transpose.submatrix g f) K L)
    (side_mono S f g K L) (side_mono S.transpose g f K L) meq
  refine ⟨Nat.succ.inj req, fun i ↦ ?_⟩
  obtain ⟨r₁,r₂⟩ := side_ranks S sg f g K L hK re i
  exact ⟨r₁,r₂,side_ranks S.transpose (fun y x ↦ sg x y) g f K L hK ce i⟩

end LogRank.HybridWeightRigidity
