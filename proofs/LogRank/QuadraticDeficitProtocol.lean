import proofs.LogRank.NormalizedSignMoments
import proofs.LogRank.PosetCliqueCount
import proofs.LogRank.StandardMonomialBasis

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
    by_cases ins:s∈F
    · simp only [L,E,PosetCliqueCount.edges,mem_union,mem_filter,ins,true_and]
      omega
    · simp only [L,E,PosetCliqueCount.edges,mem_union,mem_filter,ins,false_and,false_or]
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

/-- Every Boolean matrix satisfies the square-root bound when measured by
the number of additional dimensions in pairwise row products. -/
theorem columns [Nonempty X] (M : Matrix X Y ℤ) (H : ℕ)
    (bound : (moments (signMatrix M)).rank≤(signMatrix M).rank+H) :
    (SignSubspaceLookup.columns M).card ≤ 2^(2*Nat.clog 2 ((signMatrix M).rank+1)+Nat.sqrt (2*H)+1) := by
  classical
  let x₀ := Classical.choice (inferInstance : Nonempty X)
  let p := points (signMatrix M) x₀
  exact of_filtered M x₀ (StandardMonomialBasis.family p) (fun _ ht _ sub ↦ StandardMonomialBasis.down_closed p sub ht)
    (StandardMonomialBasis.card_family p).symm (StandardMonomialBasis.degree_count p) H bound

/-- Exact deterministic communication with a column name followed by one
public output bit. The expression contains only ranks of explicit matrices. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    ∃ p : UniversalCompletion.Protocol X Y,
      p.cost≤2*Nat.clog 2 ((signMatrix M).rank+1)+Nat.sqrt (2*((moments (signMatrix M)).rank-(signMatrix M).rank))+2 ∧
      ∀ x y,p.eval x y=M x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨.leaf 0,Nat.zero_le _,fun x ↦ isEmptyElim x⟩
  | inr nonempty =>
    have cap := columns M ((moments (signMatrix M)).rank-(signMatrix M).rank) (by omega)
    exact SignSubspaceLookup.of_columns M binary _ cap

/-- The players can use the smaller pair-product rank of the two sides. -/
theorem either_side (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    ∃ p : UniversalCompletion.Protocol X Y,
      p.cost≤2*Nat.clog 2 ((signMatrix M).rank+1)+Nat.sqrt (2*(min (moments (signMatrix M)).rank
        (moments (signMatrix M).transpose).rank-(signMatrix M).rank))+2 ∧ ∀ x y,p.eval x y=M x y := by
  let S := signMatrix M
  change ∃ p : UniversalCompletion.Protocol X Y, p.cost≤2*Nat.clog 2 (S.rank+1)+Nat.sqrt (2*(min (moments S).rank (moments S.transpose).rank-S.rank))+2 ∧ ∀ x y,p.eval x y=M x y
  by_cases le : (moments S).rank≤(moments S.transpose).rank
  · rw [min_eq_left le]
    exact protocol M binary
  · rw [min_eq_right (Nat.le_of_not_ge le)]
    obtain ⟨p,cost,ok⟩ := protocol M.transpose (fun y x ↦ binary x y)
    refine ⟨ResidueProtocol.swap p,?_,fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ok y x)⟩
    rw [ResidueProtocol.swap_cost]
    change p.cost≤2*Nat.clog 2 (S.transpose.rank+1)+Nat.sqrt (2*((moments S.transpose).rank-S.transpose.rank))+2 at cost
    simpa only [Matrix.rank_transpose] using cost

/-- The same protocol is bounded by the complementary deficit in the
observed products of basis columns. -/
theorem dual_deficit [Nonempty X] (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    ∃ (f : Fin (signMatrix M).rank → Y) (p : UniversalCompletion.Protocol X Y),
      p.cost≤2*Nat.clog 2 ((signMatrix M).rank+1)+Nat.sqrt (2*(1+(signMatrix M).rank.choose 2-
        (table (fun i ↦ (signMatrix M).col (f i))).rank))+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let S := signMatrix M
  obtain ⟨f,spans⟩ := QuadraticColumnProtocol.basis S
  let C (i : Fin S.rank) := S.col (f i)
  let H := Module.finrank ℝ (relations C)
  have signs (x : X) (y : Y) : (S x y)^2=1 := QuadraticColumnProtocol.entry_square M x y
  have le := BilinearSignDimension.rank_le S C signs (fun i x ↦ signs x (f i)) spans
  rw [Fintype.card_fin] at le
  obtain ⟨p,cost,ok⟩ := SignSubspaceLookup.of_columns M binary _ (columns M H le)
  refine ⟨f,p,?_,ok⟩
  change _≤2*Nat.clog 2 (S.rank+1)+Nat.sqrt (2*(1+S.rank.choose 2-(table C).rank))+2
  have eqn := table_deficit C
  rw [Fintype.card_fin] at eqn
  simpa only [H,eqn] using cost

end
end LogRank.QuadraticDeficitProtocol
