import proofs.PoissonConjecture.KellerMap

noncomputable section
namespace Autoproofs.Poisson

/-- The complete complex fiber of the base map, including the absence of any fourth point. -/
theorem exact_fiber (x y z : ℂ) :
    (first x y z = -1/4 ∧ second x y z = 0 ∧ third x y z = 0) ↔
    (x=0 ∧ y=0 ∧ z= -1/4) ∨ (x=1 ∧ y= -3/2 ∧ z=13/2) ∨
    (x= -1 ∧ y=3/2 ∧ z=13/2) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    let u := 1+x*y
    have hA : u*second x y z-3*x*first x y z=u*y := by
      dsimp [first,second,u]; ring
    have hB : x^3*first x y z+u^3*third x y z=x*u*(u+1) := by
      dsimp [first,third,u]; ring
    rw [h₁,h₂] at hA
    rw [h₁,h₃] at hB
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa [second] using h₂
      subst y
      exact Or.inl ⟨rfl,rfl,by simpa [first] using h₁⟩
    have prod : x * (4*u^2+4*u+x^2)=0 := by linear_combination -4*hB
    have eqB := (mul_eq_zero.mp prod).resolve_left hx
    have rel : u=1+x*y := rfl
    have eqA : 4*u^2-4*u=3*x^2 := by linear_combination -4*x*hA + 4*u*rel
    have zero : u*(2*u+1)=0 := by linear_combination (3*eqB+eqA)/8
    have hu : u= -1/2 := by
      rcases mul_eq_zero.mp zero with hu | hu
      · rw [hu] at hA
        exact False.elim (hx (by linear_combination (4/3)*hA))
      · linear_combination hu/2
    rw [hu] at eqA hA
    have factors : (x-1)*(x+1)=0 := by linear_combination -eqA/3
    rcases mul_eq_zero.mp factors with h | h
    · have : x=1 := by linear_combination h
      subst x
      have : y= -3/2 := by linear_combination 2*hA
      subst y
      exact Or.inr (Or.inl ⟨rfl,rfl,by dsimp [third] at h₃; linear_combination -h₃⟩)
    · have : x= -1 := by linear_combination h
      subst x
      have : y=3/2 := by linear_combination 2*hA
      subst y
      exact Or.inr (Or.inr ⟨rfl,rfl,by dsimp [third] at h₃; linear_combination h₃⟩)
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
      norm_num [first,second,third]

end Autoproofs.Poisson
