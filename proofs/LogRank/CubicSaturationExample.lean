import proofs.LogRank.StandardMonomialBasis
import proofs.LogRank.NormalizedSignMoments
import proofs.LogRank.BasisErrorPatterns

/-! All subsets of size at most two give a Boolean point set on which the
quadratic increment is choose(n,2), while the cubic increment vanishes.
The point set is realized exactly by normalizing a Boolean incidence
matrix at its constant row. -/

namespace LogRank.CubicSaturationExample

open Finset Submodule StandardMonomialBasis BooleanMomentSpace BasisErrorPatterns
open MultiplicativeFoldProtocol NormalizedSignMoments XorCoverProtocol

noncomputable section

variable {I Y : Type*}

/-- For a down-set of observed points, the selected standard monomials
are exactly the observed sets. Every monomial outside the down-set
vanishes identically. -/
theorem family_of_downset [Fintype I] [Fintype Y] [DecidableEq I] (p : Y → Finset I)
    (down : ∀ a∈univ.image p, ∀ b⊆a, b∈univ.image p) : family p = univ.image p := by
  classical
  apply Finset.eq_of_subset_of_card_le _ (card_family p).ge
  intro s hs
  by_contra out
  have zero : mono p s = 0 := by
    funext y
    have missing : ¬s⊆p y := fun sub ↦ out (down (p y) (mem_image_of_mem _ (mem_univ y)) s sub)
    simp [mono,missing]
  unfold family kept at hs
  have dep := (mem_filter.mp hs).2
  rw [zero] at dep
  exact dep (zero_mem _)

def truncated (S : Finset I) (t : ℕ) : Finset (Finset I) := S.powerset.filter (fun a ↦ a.card ≤ t)

theorem truncated_card (S : Finset I) (t : ℕ) : (truncated S t).card = volume S.card t := by
  classical
  have partition := card_eq_sum_card_fiberwise (f:=fun a : Finset I ↦ a.card)
    (s:=truncated S t) (t:=range (t+1))
    (fun a ha ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2))
  rw [partition,volume]
  apply sum_congr rfl
  intro j hj
  have cut : (truncated S t).filter (fun a ↦ a.card=j) = S.powersetCard j := by
    ext a
    simp only [truncated,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · exact fun ⟨⟨sub,_⟩,sz⟩ ↦ ⟨sub,sz⟩
    · rintro ⟨sub,sz⟩
      exact ⟨⟨sub,sz ▸ Nat.le_of_lt_succ (mem_range.mp hj)⟩,sz⟩
  rw [cut,card_powersetCard]

/-- Exact filtered monomial rank of a truncated Boolean cube. -/
theorem degree_dim [Fintype I] [DecidableEq I] (S : Finset I) (t k : ℕ) :
    Module.finrank ℝ (degreeSpace (Subtype.val : truncated S t → Finset I) k)
      = volume S.card (min t k) := by
  let U := truncated S t
  let p : U → Finset I := Subtype.val
  have observed : univ.image p = U := by
    ext a
    constructor
    · rintro ha
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      exact u.property
    · intro ha
      exact mem_image.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩
  have kept_eq : family p = U := by
    apply Eq.trans _ observed
    apply family_of_downset
    rw [observed]
    intro a ha b sub
    obtain ⟨inS,sz⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp inS)),(card_le_card sub).trans sz⟩
  have sizes : U.filter (fun a ↦ a.card≤k) = truncated S (min t k) := by
    ext a
    simp only [U,truncated,mem_filter,le_min_iff,and_assoc]
  rw [←degree_count p k,kept_eq,sizes,truncated_card]

private def ground (n : ℕ) : Finset (Option (Fin n)) := univ.image some

abbrev Column (n : ℕ) := ↥(truncated (ground n) 2)

/-- The anchor row is identically zero; all other rows test membership. -/
def table (n : ℕ) : Matrix (Option (Fin n)) (Column n) ℤ :=
  fun x z ↦ if x∈z.val then 1 else 0

theorem binary (n : ℕ) (x : Option (Fin n)) (z : Column n) :
    table n x z = 0 ∨ table n x z = 1 := by
  unfold table
  split <;> simp

theorem anchor (n : ℕ) (z : Column n) : table n none z = 0 := by
  have sub := mem_powerset.mp (mem_filter.mp z.property).1
  have absent : none ∉ z.val := fun mem ↦ by simpa [ground] using sub mem
  simp [table,absent]

theorem realized (n : ℕ) (z : Column n) :
    points (signMatrix (table n)) none z = z.val := by
  ext x
  have anchor_sign : signMatrix (table n) none z = 1 := by
    simp [signMatrix,signs,phase,rowBits,anchor]
  simp only [points,profile,mem_filter,mem_univ,true_and,Matrix.col_apply,anchor_sign,one_mul]
  by_cases hx : x∈z.val
  · simp [signMatrix,signs,phase,rowBits,table,hx]
  · norm_num [signMatrix,signs,phase,rowBits,table,hx]

/-- Exact monomial dimensions for the normalized sign columns of the
integer Boolean table, for all degrees (including zero). -/
theorem normalized_rank (n k : ℕ) :
    Module.finrank ℝ (degreeSpace (points (signMatrix (table n)) none) k) = volume n (min 2 k) := by
  have sz : (ground n).card = n := by simp [ground,card_image_of_injective _ (Option.some_injective (Fin n))]
  rw [show points (signMatrix (table n)) none = (Subtype.val : Column n → _) from funext (realized n)]
  rw [degree_dim,sz]

/-- The quadratic increment is choose(n,2); increasing the degree to
three adds zero dimensions. -/
theorem normalized_dimensions (n : ℕ) :
    let p := points (signMatrix (table n)) none
    Module.finrank ℝ (degreeSpace p 1) = 1+n ∧
    Module.finrank ℝ (degreeSpace p 2) = 1+n+n.choose 2 ∧
    Module.finrank ℝ (degreeSpace p 3) = 1+n+n.choose 2 := by
  dsimp only
  simp only [normalized_rank]
  simp [volume,Finset.sum_range_succ]

end
end LogRank.CubicSaturationExample
