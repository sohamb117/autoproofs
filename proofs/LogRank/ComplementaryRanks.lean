import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

/-! With an opposite row pair and an opposite column pair, adjoining a
nonzero constant to a nonzero scalar multiple of a table gains one rank. -/

namespace LogRank.ComplementaryRanks

open Matrix Submodule Module

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [CharZero K]

/-- The constant row direction belongs to the transformed row span and is
independent of the original row span. This applies to both output colours
of a real sign matrix by taking c=1/2 and b=±1/2. -/
theorem affine (S B : Matrix X Y K) (x₀ x₁ : X) (y₀ y₁ : Y)
    (neg_row : ∀ y, S x₁ y = -S x₀ y) (neg_col : ∀ x, S x y₁ = -S x y₀)
    (c b : K) (hc : c ≠ 0) (hb : b ≠ 0) (relation : ∀ x y, B x y = c + b*S x y) :
    B.rank = S.rank+1 := by
  let e : Y → K := fun _ ↦ 1
  let U := span K (Set.range S.row)
  let V := span K ({e} : Set (Y → K))
  let W := span K (Set.range B.row)
  have rowS (x : X) : S.row x ∈ U := subset_span ⟨x,rfl⟩
  have rowB (x : X) : B.row x ∈ W := subset_span ⟨x,rfl⟩
  have eV : e ∈ V := subset_span (Set.mem_singleton e)
  have eW : e ∈ W := by
    have form : e = (2*c)⁻¹ • (B.row x₀ + B.row x₁) := by
      funext y
      change 1 = (2*c)⁻¹ * (B x₀ y + B x₁ y)
      rw [relation,relation,neg_row]
      field_simp
      ring
    rw [form]
    exact W.smul_mem _ (W.add_mem (rowB _) (rowB _))
  have spans : W = U ⊔ V := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      have form : B.row x = c • e + b • S.row x := by
        funext y
        change B x y = c*1 + b*S x y
        simpa using relation x y
      rw [form]
      exact (U ⊔ V).add_mem ((U ⊔ V).smul_mem _ ((show V ≤ U ⊔ V from le_sup_right) eV))
        ((U ⊔ V).smul_mem _ ((show U ≤ U ⊔ V from le_sup_left) (rowS x)))
    · apply sup_le
      · apply span_le.mpr
        rintro _ ⟨x,rfl⟩
        have form : S.row x = b⁻¹ • (B.row x - c • e) := by
          funext y
          change S x y = b⁻¹ * (B x y - c*1)
          rw [relation,mul_one,add_sub_cancel_left]
          field_simp
        rw [form]
        exact W.smul_mem _ (W.sub_mem (rowB x) (W.smul_mem _ eW))
      · exact span_le.mpr (Set.singleton_subset_iff.mpr eW)
  let sumEval := LinearMap.proj (R := K) (φ := fun _ : Y ↦ K) y₀ +
    LinearMap.proj (R := K) (φ := fun _ : Y ↦ K) y₁
  have vanish : U ≤ LinearMap.ker sumEval := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    change S x y₀ + S x y₁ = 0
    rw [neg_col,add_neg_cancel]
  have disjoint : Disjoint U V := by
    apply disjoint_span_singleton_of_not_mem
    intro hm
    have impossible : (1:K)+1=0 := vanish hm
    norm_num at impossible
  have enz : e ≠ 0 := fun h ↦ one_ne_zero (congrFun h y₀)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [disjoint.eq_bot,finrank_bot,add_zero,show finrank K V=1 from finrank_span_singleton enz,←spans] at dim
  exact B.rank_eq_finrank_span_row.trans (dim.trans (congrArg (·+1) S.rank_eq_finrank_span_row.symm))

/-- For a sign table the two displayed matrices are its positive and
negative entry indicators, respectively. -/
theorem colours (S : Matrix X Y K) (x₀ x₁ : X) (y₀ y₁ : Y)
    (neg_row : ∀ y, S x₁ y = -S x₀ y) (neg_col : ∀ x, S x y₁ = -S x y₀) :
    (Matrix.of (fun x y ↦ (1+S x y)/2)).rank = S.rank+1 ∧
    (Matrix.of (fun x y ↦ (1-S x y)/2)).rank = S.rank+1 := by
  constructor
  · apply affine S _ x₀ x₁ y₀ y₁ neg_row neg_col (1/2) (1/2) (by norm_num) (by norm_num)
    intro x y
    change (1+S x y)/2 = 1/2+(1/2)*S x y
    ring
  · apply affine S _ x₀ x₁ y₀ y₁ neg_row neg_col (1/2) (-(1/2)) (by norm_num) (by norm_num)
    intro x y
    change (1-S x y)/2 = 1/2+(-(1/2))*S x y
    ring

end LogRank.ComplementaryRanks
