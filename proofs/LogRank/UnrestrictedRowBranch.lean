import proofs.LogRank.DensePrimeRowProfiles

/-! A row-matroid branch decomposition may choose an arbitrary prime
characteristic at each edge. There is no bound on the number of primes
used by the entire tree. -/

namespace LogRank.UnrestrictedRowBranch

open Matrix RankWidthTree RankWidthDrop RankCutProtocol SpanOverlapCut
open DensePrimeProtocol DenseRankWindows UniversalCompletion XorCoverProtocol

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Every field is tested on full-column row vectors. -/
def width (M : Matrix X Y ℤ) (T : RankWidthTree.Tree X) (w : ℕ) : Prop :=
  ∀ s, T.EdgeCut s → ∃ p : Nat.Primes, let R := M.map (Int.castRingHom (ZMod p.val))
    rowRank R s + rowRank R (Finset.univ \ s) ≤ R.rank+w

private noncomputable abbrev rr (K : Type*) [Field K] (M : Matrix X Y ℤ) (P : Finset X) :=
  rowRank (M.map (Int.castRingHom K)) P

/-- On a set of rows whose rank exceeds 2w+1 in every prime field, choose
a cardinality-balanced edge. Its certifying characteristic gives a drop of
at least one quarter on one of the two parts. -/
theorem dense_part (M : Matrix X Y ℤ) (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ)
    (w : ℕ) (cert : width M T w) (P : Finset X) :
    (∃ p : Nat.Primes, rr (ZMod p.val) M P ≤ 2*w+1) ∨
    ∃ L ⊆ P, P.card ≤ 3*L.card ∧ ∃ p : Nat.Primes, 4*rr (ZMod p.val) M L ≤ 3*rr (ZMod p.val) M P := by
  classical
  by_cases small : ∃ p : Nat.Primes, rr (ZMod p.val) M P ≤ 2*w+1
  · exact .inl small
  have hard (p : Nat.Primes) : 2*w+1 < rr (ZMod p.val) M P := Nat.lt_of_not_ge (fun h ↦ small ⟨p,h⟩)
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  have rank_bound : rr (ZMod two.val) M P ≤ P.card := (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe P)
  have large := hard two
  obtain ⟨s,edge,dense,sparse⟩ := RankWidthTree.balanced_edge T P (cover ▸ Finset.subset_univ _) (by omega)
  obtain ⟨p,overlap⟩ := cert s edge
  have rank_split := SpanOverlapCut.rows (M.map (Int.castRingHom (ZMod p.val))) s w overlap P
  have total := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : P ∩ s ⊆ P)
  have parent := hard p
  by_cases left : 4*rr (ZMod p.val) M (P ∩ s) ≤ 3*rr (ZMod p.val) M P
  · exact .inr ⟨P ∩ s,Finset.inter_subset_left,dense,p,left⟩
  · refine .inr ⟨P \ (P ∩ s),Finset.sdiff_subset,by omega,p,?_⟩
    change rr (ZMod p.val) M (P ∩ s) + rr (ZMod p.val) M (P \ (P ∩ s)) ≤ rr (ZMod p.val) M P+w at rank_split
    omega

/-- The number of nested thirds charged by the prime-field recursion. -/
def steps (d : ℕ) := (4*(8*d*d+1))*(8*(d+1))

theorem row_corners (M : Matrix X Y ℤ) (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ)
    (w : ℕ) (cert : width M T w) : DensePrimeRowProfiles.Corners M 3 4 (2*w+1) := by
  intro P hard
  rcases dense_part M T cover w cert P with ⟨p,small⟩|hit
  · exact ((Nat.not_le_of_gt (hard p)) small).elim
  · exact hit

/-- All rows can be encoded with a polylogarithmic number of bits at
polylogarithmic width, independent of the number of prime characteristics
certifying different edges. -/
theorem profiles (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w d : ℕ) (cert : width M T w)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d) :
    (rows M).card ≤ 3^(steps d)*2^(2*w+1) :=
  DensePrimeRowProfiles.profiles_exact M binary 3 4 (2*w+1) d (by decide) (by decide) rank
    (row_corners M T cover w cert)

/-- Alice sends a row profile; Bob announces the output. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree X) (cover : T.leaves=Finset.univ) (w d : ℕ) (cert : width M T w)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ 2*(steps d)+2*w+2 ∧ ∀ x y,p.eval x y=M x y := by
  let t := steps d
  have num := profiles M binary T cover w d cert rank
  have power : 3^t ≤ ((2:ℕ)^2)^t := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at power
  have bound : (rows M).card ≤ 2^(2*t+2*w+1) := by
    rw [show 2*t+2*w+1=2*t+(2*w+1) by omega,pow_add]
    exact num.trans (Nat.mul_le_mul_right _ power)
  exact TwoMessageProtocol.few_rows M binary _ bound

end LogRank.UnrestrictedRowBranch
