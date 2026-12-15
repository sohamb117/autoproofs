import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ConicWitness
open Polynomial
variable {F I : Type*} [Field F] [Fintype I]

/-- Subtract consecutive evaluation identities to get a cubic multiplier. -/
theorem consecutive {b c : F} (x : F) (s₀ s₁ q₀ q₁ : F[X])
    (first : c - s₀.eval x * b = q₀.eval x)
    (next : x*c - s₁.eval x * b = q₁.eval x) :
    (X*s₀ - s₁).eval x * b = (q₁ - X*q₀).eval x := by
  simp only [eval_sub,eval_mul,eval_X]
  rw [← first, ← next]
  ring

/-- Evaluations of a quartic whose shifted values are again quartic at seven
distinct points are already quadratic. -/
theorem shift_forces_quadratic (points : Finset F) (size : 7 ≤ points.card)
    (p q : F[X]) (hp : p.natDegree ≤ 4) (hq : q.natDegree ≤ 4)
    (eq : ∀ x ∈ points, x^2*p.eval x = q.eval x) : p.natDegree ≤ 2 := by
  classical
  by_cases pz : p=0
  · simp [pz]
  have deg : (X^2 * p - q).natDegree ≤ 6 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_X_pow_mul 2 pz]
      omega
    · omega
  have vanish : X^2 * p - q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : points => (i : F))
        Subtype.val_injective
    · intro i
      simp [eq i.val i.property]
    · simp only [Fintype.card_coe]
      omega
  have h := congrArg Polynomial.natDegree (sub_eq_zero.mp vanish)
  rw [natDegree_X_pow_mul 2 pz] at h
  omega

private theorem root_count (h : F[X]) (hn : h ≠ 0) (points : Finset F)
    (zeros : ∀ x ∈ points, h.eval x=0) : points.card ≤ h.natDegree := by
  classical
  by_contra! small
  apply hn
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h
      (f := fun i : points => (i : F)) Subtype.val_injective
  · intro i
    exact zeros i.val i.property
  · simpa using small

/-- A nonzero cubic cannot send all coordinate vectors on fourteen parameters
of multiplicity at most two into degree-seven polynomial evaluations. -/
theorem cubic_trap [DecidableEq F] (t : I → F) (h : F[X]) (hn : h ≠ 0) (deg : h.natDegree ≤ 3)
    (twice : ∀ a : F, (Finset.univ.filter (fun i : I => t i=a)).card ≤ 2)
    (trapped : ∀ w : I → F, ∃ q : F[X], q.natDegree ≤ 7 ∧
      ∀ i, q.eval (t i) = h.eval (t i) * w i) : Fintype.card I ≤ 11 := by
  classical
  let s := Finset.univ.image t
  let roots := s.filter (fun a => h.eval a=0)
  have roots_le : roots.card ≤ 3 :=
    (root_count h hn roots fun a ha => (Finset.mem_filter.mp ha).2).trans deg
  have sing (a : F) (nz : h.eval a ≠ 0) :
      (Finset.univ.filter (fun i : I => t i=a)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have ti := (Finset.mem_filter.mp hi).2
    have tj := (Finset.mem_filter.mp hj).2
    obtain ⟨q,_,values⟩ := trapped (fun k => if k=i then 1 else 0)
    have vi := values i
    have vj := values j
    simp [ti] at vi
    simp [tj,Ne.symm ne] at vj
    exact nz (vi.symm.trans vj)
  have size : s.card ≤ 8 := by
    by_contra! more
    have exists_nz : ∃ i, h.eval (t i) ≠ 0 := by
      by_contra! allzero
      have z := root_count h hn s (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        exact allzero i)
      omega
    obtain ⟨i,ni⟩ := exists_nz
    obtain ⟨q,dq,v⟩ := trapped (fun k => if k=i then 1 else 0)
    have qi : q.eval (t i) ≠ 0 := by simpa [v] using ni
    have nq : q ≠ 0 := fun eq => qi (by simp [eq])
    have few := root_count q nq (s.erase (t i)) (by
      intro a ha
      obtain ⟨neq,mem⟩ := Finset.mem_erase.mp ha
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mem
      have ki : k ≠ i := fun eq => neq (congrArg t eq)
      simp [v,ki])
    have ti : t i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.card_erase_of_mem ti] at few
    omega
  have count := Finset.card_eq_sum_card_image t Finset.univ
  rw [Finset.card_univ] at count
  have bound : Fintype.card I ≤ ∑ a ∈ s, (1 + if h.eval a=0 then 1 else 0) := by
    rw [count]
    apply Finset.sum_le_sum
    intro a _
    by_cases z : h.eval a=0
    · simpa [z] using twice a
    · simpa [z] using sing a z
  have total : (∑ a ∈ s, (1 + if h.eval a=0 then 1 else 0)) = s.card + roots.card := by
    simp [roots,Finset.sum_add_distrib]
  rw [total] at bound
  omega

/-- A group of repeated parameters has one scalar sum constraint and at most
one independent coefficient difference once its image and row lines are fixed. -/
theorem repeated_group_bound (u v : (I → F) →ₗ[F] F)
    (joint : ∀ a, u a=0 → v a=0 → a=0) : Fintype.card I ≤ 2 := by
  let p := u.prod v
  have hinj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    exact joint a (congrArg Prod.fst ha) (congrArg Prod.snd ha)
  have bound := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank F (I → F) ≤ Module.finrank F (F × F) at bound
  simpa [Module.finrank_prod,Module.finrank_pi] using bound

#print axioms repeated_group_bound
#print axioms consecutive
#print axioms shift_forces_quadratic
#print axioms cubic_trap
end ConicWitness
