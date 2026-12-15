import proofs.MatrixMultiplicationRank.StructuralDefect

namespace ReachableImages
open Module LinearMap Submodule
variable {F V Y Z T : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- Enlarge the reached span by every term whose outgoing test is nonzero there. -/
noncomputable def step (A : T → Y →ₗ[F] V) (C : T → V →ₗ[F] Z) (U : Submodule F V) :
    Submodule F V := U ⊔ ⨆ t : {t // ¬ U ≤ LinearMap.ker (C t)}, LinearMap.range (A t.1)

theorem lt_step (A : T → Y →ₗ[F] V) (C : T → V →ₗ[F] Z) (U : Submodule F V)
    (cross : ∃ t, ¬U ≤ LinearMap.ker (C t) ∧ ¬LinearMap.range (A t) ≤ U) : U < step A C U := by
  obtain ⟨t,hit,out⟩ := cross
  refine lt_of_le_of_ne le_sup_left ?_
  intro eq
  have inc : LinearMap.range (A t) ≤ step A C U :=
    (le_iSup (fun h : {t // ¬ U ≤ LinearMap.ker (C t)} => LinearMap.range (A h.1)) ⟨t,hit⟩).trans le_sup_right
  exact out (eq ▸ inc)

/-- In dimension three all of the space is reached after at most two strict enlargements. -/
theorem two_steps_top [FiniteDimensional F V] (dim : finrank F V ≤ 3)
    (A : T → Y →ₗ[F] V) (C : T → V →ₗ[F] Z) (U : Submodule F V) (nz : U ≠ ⊥)
    (cross : ∀ W : Submodule F V, W ≠ ⊥ → W ≠ ⊤ →
      ∃ t, ¬ W ≤ LinearMap.ker (C t) ∧ ¬ LinearMap.range (A t) ≤ W) :
    step A C (step A C U) = ⊤ := by
  by_contra miss
  have h1 : U ≤ step A C U := le_sup_left
  have h2 : step A C U ≤ step A C (step A C U) := le_sup_left
  have nt2 : step A C U ≠ ⊤ := fun h => miss (top_unique (by simpa [h] using h2))
  have nt1 : U ≠ ⊤ := fun h => nt2 (top_unique (by simpa [h] using h1))
  have nz2 : step A C U ≠ ⊥ := fun h => nz (le_bot_iff.mp (h ▸ h1))
  have pos : finrank F U ≠ 0 := fun z => nz (Submodule.finrank_eq_zero.mp z)
  have a := Submodule.finrank_lt_finrank_of_lt (lt_step A C U (cross U nz nt1))
  have b := Submodule.finrank_lt_finrank_of_lt (lt_step A C (step A C U) (cross _ nz2 nt2))
  have c := Submodule.finrank_lt miss
  omega

#print axioms lt_step
#print axioms two_steps_top
end ReachableImages
