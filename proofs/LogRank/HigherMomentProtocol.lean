import proofs.LogRank.HigherMomentCount
import proofs.LogRank.MomentPlateau
import proofs.LogRank.CubicSaturationExample
import proofs.LogRank.QuadraticDeficitProtocol

/-! A small layer of the Boolean evaluation ranks bounds the maximum size
of a standard monomial and hence the total number of normalized columns. -/

namespace LogRank.HigherMomentProtocol

open Finset Matrix BooleanMomentSpace StandardMonomialBasis NormalizedSignMoments
open MultiplicativeFoldProtocol UniversalCompletion

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def hilbert (S : Matrix X Y ℝ) (x₀ : X) (d : ℕ) := Module.finrank ℝ (degreeSpace (points S x₀) d)

/-- Small rank growth at a single chosen degree suffices. The protocol names
the column direction and its sign, followed by the public output bit. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (x₀ : X) (k B : ℕ)
    (pos : 0<B) (growth : hilbert (signMatrix M) x₀ (k+1)-hilbert (signMatrix M) x₀ k<B.choose (k+1)) :
    ∃ p : Protocol X Y,p.cost≤(B-1)*Nat.clog 2 (signMatrix M).rank+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let S := signMatrix M
  let pts := points S x₀
  let F := family pts
  let H := hilbert S x₀ (k+1)-hilbert S x₀ k
  have signs (x : X) (y : Y) : (S x y)^2=1 := QuadraticColumnProtocol.entry_square M x y
  have low : (F.filter (fun s ↦ s.card≤1)).card≤S.rank := ((degree_count pts 1).trans (degree_one S x₀ signs)).le
  have cap : (F.filter (fun s ↦ s.card=k+1)).card≤H := (layer_count pts k).le
  have count := HigherMomentCount.count_power F (fun _ ht _ sub ↦ down_closed pts sub ht) S.rank (k+1) H B low cap growth pos
  have both := profile_count M x₀
  rw [←card_family pts] at both
  have bound : (SignSubspaceLookup.columns M).card≤2^((B-1)*Nat.clog 2 S.rank+1) :=
    both.trans ((Nat.mul_le_mul_left 2 count).trans_eq (by rw [pow_succ,Nat.mul_comm]))
  exact SignSubspaceLookup.of_columns M binary _ bound

/-- When all cubic evaluations lie in the quadratic space, the cost is
logarithmic independently of the actual quadratic rank. -/
theorem cubic_saturation (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (x₀ : X)
    (saturated : hilbert (signMatrix M) x₀ 3=hilbert (signMatrix M) x₀ 2) :
    ∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 (signMatrix M).rank+2 ∧ ∀ x y,p.eval x y=M x y := by
  apply protocol M binary x₀ 2 3 (by decide)
  rw [saturated]
  simp

/-- The growth test uses ordinary ranks of two completely specified matrices
of products of original rows. No canonical choices or bases are required. -/
theorem of_product_ranks (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (k B : ℕ)
    (pos : 0<B) (growth : (HigherSignMoments.raw (signMatrix M) (k+1)).rank-
      (HigherSignMoments.raw (signMatrix M) k).rank<B.choose (k+1)) :
    ∃ p : Protocol X Y,p.cost≤(B-1)*Nat.clog 2 (signMatrix M).rank+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨.leaf 0,Nat.zero_le _,fun x ↦ isEmptyElim x⟩
  | inr ne =>
    let x₀ := Classical.choice ne
    apply protocol M binary x₀ k B pos
    simp only [hilbert,HigherSignMoments.degree_rank (signMatrix M) x₀ (QuadraticColumnProtocol.entry_square M)]
    exact growth

/-- The quadratic and cubic raw ranks agree, so two coordinate names suffice
as a bound on the length of the message naming a direction. -/
theorem of_cubic_saturation (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (saturated : (HigherSignMoments.raw (signMatrix M) 3).rank=(HigherSignMoments.raw (signMatrix M) 2).rank) :
    ∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 (signMatrix M).rank+2 ∧ ∀ x y,p.eval x y=M x y := by
  apply of_product_ranks M binary 2 3 (by decide)
  rw [saturated]
  simp

/-- A plateau determines the number of normalized directions exactly. The
binary index for these directions can be substantially shorter than the
uniform degree-times-log-rank estimate. -/
theorem exact_plateau (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (d : ℕ)
    (plateau : (HigherSignMoments.raw (signMatrix M) (d+1)).rank=(HigherSignMoments.raw (signMatrix M) d).rank) :
    ∃ p : Protocol X Y,p.cost≤Nat.clog 2 (HigherSignMoments.raw (signMatrix M) d).rank+2 ∧
      ∀ x y,p.eval x y=M x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨.leaf 0,Nat.zero_le _,fun x ↦ isEmptyElim x⟩
  | inr ne =>
    let t := (HigherSignMoments.raw (signMatrix M) d).rank
    have count : (SignSubspaceLookup.columns M).card≤2*t := MomentPlateau.columns (signMatrix M)
      (Classical.choice ne) (QuadraticColumnProtocol.entry_square M) d plateau
    have cap : (SignSubspaceLookup.columns M).card≤2^(Nat.clog 2 t+1) :=
      count.trans ((Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1<2) t)).trans_eq (by rw [pow_succ,Nat.mul_comm]))
    exact SignSubspaceLookup.of_columns M binary _ cap

/-- A concrete sign table can have the largest possible degree-two increment
for n independent Boolean coordinates while the cubic test still succeeds. -/
theorem example_ranks (n : ℕ) :
    let S := signMatrix (CubicSaturationExample.table n)
    S.rank=1+n ∧ (HigherSignMoments.raw S 2).rank=1+n+n.choose 2 ∧
      (HigherSignMoments.raw S 3).rank=1+n+n.choose 2 := by
  let S := signMatrix (CubicSaturationExample.table n)
  have hs (x) (y) : (S x y)^2=1 := QuadraticColumnProtocol.entry_square _ x y
  obtain ⟨linear,quad,cubic⟩ := CubicSaturationExample.normalized_dimensions n
  exact ⟨(degree_one S none hs).symm.trans linear,(HigherSignMoments.degree_rank S none hs 2).symm.trans quad,
    (HigherSignMoments.degree_rank S none hs 3).symm.trans cubic⟩

theorem example_protocol (n : ℕ) :
    ∃ p : Protocol _ _,p.cost≤2*Nat.clog 2 (n+1)+2 ∧ ∀ x y,p.eval x y=CubicSaturationExample.table n x y := by
  obtain ⟨linear,second,third⟩ := example_ranks n
  obtain ⟨p,le,ok⟩ := of_cubic_saturation _ (CubicSaturationExample.binary n) (third.trans second.symm)
  exact ⟨p,by simpa only [linear,Nat.add_comm 1 n] using le,ok⟩

end
end LogRank.HigherMomentProtocol
