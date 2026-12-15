import proofs.LogRank.DensePrimeTerminal
import proofs.LogRank.AdaptiveUnrestrictedBranch

/-! Quadratic and subquadratic rank-bit bounds for one-way row profiles
of a tree whose different edge cuts can be certified in different fields. -/

namespace LogRank.UnrestrictedRowBranchHistory

open Matrix RankWidthTree XorCoverProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

/-- The elementary prime count gives a quadratic density exponent. -/
def steps (d : ℕ) := 8*(d+1)*(8*d+1)

/-- Large prime labels consume more determinant bits, giving a smaller
exponent when the threshold is chosen in terms of d. -/
def weightedSteps (d u : ℕ) := 8*(d+1)*(2^u+8*d/u+1)

theorem profiles (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w d : ℕ) (cert : UnrestrictedRowBranch.width M T w)
    (rank : (M.map (Int.castRingHom ℝ)).rank≤2^d) :
    (rows M).card ≤ 3^(steps d)*2^(2*w+1) :=
  DensePrimeTerminal.profiles_exact M binary 3 4 (2*w+1) d (by decide) (by decide) rank
    (UnrestrictedRowBranch.row_corners M T cover w cert)

theorem weighted_profiles (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w d u : ℕ) (hu : 0<u)
    (cert : UnrestrictedRowBranch.width M T w) (rank : (M.map (Int.castRingHom ℝ)).rank≤2^d) :
    (rows M).card ≤ 3^(weightedSteps d u)*2^(2*w+1) :=
  DensePrimeTerminal.profiles_weighted M binary 3 4 (2*w+1) d u (by decide) (by decide) hu rank
    (UnrestrictedRowBranch.row_corners M T cover w cert)

omit [Fintype Y] [DecidableEq X] in
private theorem name_row (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w t : ℕ)
    (num : (rows M).card ≤ 3^t*2^(2*w+1)) :
    ∃ p : Protocol X Y, p.cost≤2*t+2*w+2 ∧ ∀ x y,p.eval x y=M x y := by
  have power : 3^t ≤ ((2:ℕ)^2)^t := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at power
  have bound : (rows M).card ≤ 2^(2*t+2*w+1) := by
    rw [show 2*t+2*w+1=2*t+(2*w+1) by omega,pow_add]
    exact num.trans (Nat.mul_le_mul_right _ power)
  exact TwoMessageProtocol.few_rows M binary _ bound

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w d : ℕ) (cert : UnrestrictedRowBranch.width M T w)
    (rank : (M.map (Int.castRingHom ℝ)).rank≤2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 2*steps d+2*w+2 ∧ ∀ x y,p.eval x y=M x y :=
  name_row M binary w _ (profiles M binary T cover w d cert rank)

theorem weighted_protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w d u : ℕ) (hu : 0<u)
    (cert : UnrestrictedRowBranch.width M T w) (rank : (M.map (Int.castRingHom ℝ)).rank≤2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 2*weightedSteps d u+2*w+2 ∧ ∀ x y,p.eval x y=M x y :=
  name_row M binary w _ (weighted_profiles M binary T cover w d u hu cert rank)

/-- An explicit O(d²/log₂ d + w) bound, where 2^d bounds real rank. -/
theorem subquadratic_protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w d : ℕ) (hd : 4≤d)
    (cert : UnrestrictedRowBranch.width M T w) (rank : (M.map (Int.castRingHom ℝ)).rank≤2^d) :
    ∃ p : Protocol X Y, p.cost ≤ (640*d*(d+1))/d.log2+2*w+2 ∧ ∀ x y,p.eval x y=M x y := by
  let u := DensePrimePopulation.threshold d
  obtain ⟨hu,_,hlog⟩ := DensePrimePopulation.threshold_bounds d hd
  obtain ⟨p,bits,eval⟩ := weighted_protocol M binary T cover w d u hu cert rank
  have depth := DensePrimePopulation.depth_log_bound 4 d (by decide) hd
  change d.log2*(weightedSteps d u) ≤ 320*d*(d+1) at depth
  have log_pos : 0<d.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have cap : 2*weightedSteps d u ≤ (640*d*(d+1))/d.log2 := by
    apply (Nat.le_div_iff_mul_le log_pos).mpr
    calc
      2*weightedSteps d u * d.log2 = 2*(d.log2 * weightedSteps d u) := by ring
      _ ≤ 2*(320*d*(d+1)) := Nat.mul_le_mul_left 2 depth
      _ = _ := by ring
  exact ⟨p,by omega,eval⟩

/-- Edges can choose arbitrary fields, including extensions and
characteristic zero, independently. -/
theorem arbitrary_fields {I : Type*} (F : I → Type*) [∀ i, Field (F i)]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w d : ℕ) (hd : 4≤d)
    (low : AdaptiveUnrestrictedBranch.tree F M w) (rank : (M.map (Int.castRingHom ℝ)).rank≤2^d) :
    ∃ p : Protocol X Y, p.cost ≤ (640*d*(d+1))/d.log2+2*w+2 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨T,cover,cert⟩ := low
  exact subquadratic_protocol M binary T cover w d hd (AdaptiveUnrestrictedBranch.prime_width F M T w cert) rank

end LogRank.UnrestrictedRowBranchHistory
