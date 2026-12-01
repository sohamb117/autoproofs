import proofs.LogRank.NormalizedSignMoments
import proofs.LogRank.PosetCliqueCount

/-! A down-set basis for the normalized Boolean profiles bounds the number
of columns by a square-root function of the quadratic rank deficit. -/

namespace LogRank.QuadraticDeficitProtocol

open Finset Matrix Submodule QuadraticCoefficientSpace QuadraticProductDimension
open BooleanMomentSpace BilinearSignDimension NormalizedSignMoments MultiplicativeFoldProtocol

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem pair_count {I : Type*} (F : Finset (Finset I)) :
    (F.filter (fun s ↦ s.card≤1)).card + (PosetCliqueCount.edges F).card = (F.filter (fun s ↦ s.card≤2)).card := by
  classical
  let L := F.filter (fun s ↦ s.card≤1)
  let E := PosetCliqueCount.edges F
  have dis : Disjoint L E := by
    rw [Finset.disjoint_left]
    intro s hl he
    have a := (mem_filter.mp hl).2
    have b := (mem_filter.mp he).2
    change s.card≤1 at a
    change s.card=2 at b
    omega
  have all : L∪E=F.filter (fun s ↦ s.card≤2) := by
    ext s
    by_cases ins:s∈F <;> simp only [L,E,PosetCliqueCount.edges,mem_union,mem_filter,ins,true_and,false_and,false_or] <;> omega
  exact (card_union_of_disjoint dis).symm.trans (congrArg card all)

/-- Independent of the number of original rows: only the ranks of Boolean
monomials of degrees one and two enter the dimension bound. -/
theorem of_filtered [DecidableEq X] (M : Matrix X Y ℤ) (x₀ : X) (F : Finset (Finset X))
    (down : ∀ a∈F,∀ b⊆a,b∈F)
    (total : (univ.image (points (signMatrix M) x₀)).card=F.card)
    (layers : ∀ k : ℕ,(F.filter (fun s ↦ s.card≤k)).card=Module.finrank ℝ (degreeSpace (points (signMatrix M) x₀) k))
    (H : ℕ) (moments_le : (moments (signMatrix M)).rank≤(signMatrix M).rank+H) :
    (SignSubspaceLookup.columns M).card ≤ 2^(2*Nat.clog 2 ((signMatrix M).rank+1)+Nat.sqrt (2*H)+1) := by
  classical
  let S := signMatrix M
  have signs (x : X) (y : Y) : (S x y)^2=1 := QuadraticColumnProtocol.entry_square M x y
  have low : (F.filter (fun s ↦ s.card≤1)).card=S.rank := (layers 1).trans (degree_one S x₀ signs)
  have high := (layers 2).le.trans ((second_rank S x₀ signs).trans moments_le)
  change (F.filter (fun s ↦ s.card≤2)).card ≤ S.rank+H at high
  have pairs := pair_count F
  have cap : (PosetCliqueCount.edges F).card≤H := by omega
  have count := PosetCliqueCount.count_profile F down S.rank H low.le cap
  have twice := profile_count M x₀
  rw [total] at twice
  exact twice.trans ((Nat.mul_le_mul_left 2 count).trans_eq (by rw [pow_succ,Nat.mul_comm]))

end
end LogRank.QuadraticDeficitProtocol
