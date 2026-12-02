import Mathlib.Data.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Binary tangent residuals admit three choices of a rank-one basis. Their
spans cover every local 2×2 matrix. Optimality of the full decomposition then
forces the ordinary pair span to have zero intersection with the whole block. -/
namespace TangentSpanDisjoint

abbrev F := ZMod 2
abbrev V := Fin 2 → F
abbrev M := Fin 2 → Fin 2 → F

def outer (v w : V) : M := fun i j => v i * w j

def point : Fin 3 → V := ![![1,0], ![0,1], ![1,1]]

/-- The three triples of rank-one matrices all contain the top-left entry. -/
def generator (j : Fin 3) : Fin 3 → M := ![
  ![outer (point 0) (point 0), outer (point 0) (point 1), outer (point 1) (point 0)],
  ![outer (point 0) (point 0), outer (point 1) (point 1), outer (point 2) (point 2)],
  ![outer (point 0) (point 0), outer (point 2) (point 1), outer (point 1) (point 2)]] j

def pureSlice := outer (point 0) (point 0)
def tangentSlice := outer (point 0) (point 1) + outer (point 1) (point 0)

def combination (j : Fin 3) (u : Fin 3 → F) : M := ∑ k, u k • generator j k

set_option maxHeartbeats 0 in
theorem covers_block : ∀ m : M, ∃ j : Fin 3, ∃ u : Fin 3 → F, m = combination j u :=
  by decide +kernel

set_option maxHeartbeats 0 in
theorem covers_slices : ∀ j : Fin 3,
    (∃ u : Fin 3 → F, pureSlice = combination j u) ∧
    (∃ u : Fin 3 → F, tangentSlice = combination j u) := by decide +kernel

/-- In a minimal product formula, deleting one pair matrix cannot leave all
slices in the span of the others: new first-factor coefficients would give a
shorter formula. This slice formulation implies independence of the pairs. -/
theorem independent_of_minimal {K N I J : Type*} [Field K] [AddCommGroup N] [Module K N]
    (v : I → N) (T : J → N)
    (cover : ∀ j, T j ∈ Submodule.span K (Set.range v))
    (minimal : ∀ i, ¬ ∀ j, T j ∈ Submodule.span K (v '' (Set.univ \ {i}))) :
    LinearIndependent K v := by
  apply linearIndependent_iff_not_mem_span.mpr
  intro i h
  apply minimal i
  have le : Submodule.span K (Set.range v) ≤
      Submodule.span K (v '' (Set.univ \ {i})) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    by_cases ht : t = i
    · simpa [ht] using h
    · exact Submodule.subset_span ⟨t, by simpa using ht, rfl⟩
  exact fun j => le (cover j)

/-- Independence for each of the three optimal expansions implies disjointness
from the whole image of the binary matrix space, including nonsimple sums. -/
theorem disjoint_block {I N : Type*} [AddCommGroup N] [Module F N]
    (a : I → N) (f : M →ₗ[F] N)
    (ind : ∀ j : Fin 3, LinearIndependent F (Sum.elim a fun k => f (generator j k))) :
    Disjoint (Submodule.span F (Set.range a)) (LinearMap.range f) := by
  rw [Submodule.disjoint_def]
  rintro z hz ⟨m, rfl⟩
  obtain ⟨j,u,hm⟩ := covers_block m
  have hj : Disjoint (Submodule.span F (Set.range a))
      (Submodule.span F (Set.range fun k => f (generator j k))) :=
    (linearIndependent_sum.mp (ind j)).2.2
  apply Submodule.disjoint_def.mp hj (f m) hz
  rw [hm, combination, map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

#print axioms covers_block
#print axioms covers_slices
#print axioms independent_of_minimal
#print axioms disjoint_block

end TangentSpanDisjoint
