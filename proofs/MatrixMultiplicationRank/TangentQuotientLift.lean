import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Two missing coordinates of a tensor decomposition can be lifted independently.
In coordinates adapted to a tangent plane, the first missing residual slice is a
rank-one matrix and the second belongs to its tangent space. -/
namespace TangentQuotientLift

variable {F I L J K : Type*} [Field F]

abbrev Mat (F J K : Type*) := J → K → F

def outer (b : J → F) (c : K → F) : Mat F J K := fun j k => b j * c k

def fixLeft (b : J → F) : (K → F) →ₗ[F] Mat F J K where
  toFun := outer b
  map_add' x y := by ext j k; exact mul_add _ _ _
  map_smul' a x := by ext j k; exact mul_left_comm _ _ _

def fixRight (c : K → F) : (J → F) →ₗ[F] Mat F J K where
  toFun := fun b => outer b c
  map_add' x y := by ext j k; exact add_mul _ _ _
  map_smul' a x := by ext j k; exact mul_assoc _ _ _

def tangent (b : J → F) (c : K → F) : Submodule F (Mat F J K) :=
  LinearMap.range (fixLeft b) ⊔ LinearMap.range (fixRight c)

/-- A center and a tangent slice have the two displayed sets of free factors. -/
theorem mem_tangent {b : J → F} {c : K → F} {z : Mat F J K} :
    z ∈ tangent b c ↔ ∃ (dc : K → F) (db : J → F), outer b dc + outer db c = z := by
  constructor
  · intro h
    obtain ⟨_, ⟨dc, rfl⟩, _, ⟨db, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
    exact ⟨dc, db, hsum⟩
  · rintro ⟨dc, db, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨dc, rfl⟩, _, ⟨db, rfl⟩, rfl⟩

section Slices
variable [Fintype L] {V : Type*} [AddCommGroup V] [Module F V]

def ordinarySpan (G : L → V) := Submodule.span F (Set.range G)

def slice (G : L → V) (w : L → F) : V := ∑ l, w l • G l

/-- The quotient decomposition fixes the coefficients at each retained
coordinate. Both omitted coordinates of every first factor remain free. -/
def Fits (T : Sum Bool I → V) (G : L → V) (q : I → L → F) (z₀ z₁ : V) : Prop :=
  ∃ w : Sum Bool I → L → F,
    (∀ i, w (.inr i) = q i) ∧
    T (.inl false) = slice G (w (.inl false)) + z₀ ∧
    T (.inl true) = slice G (w (.inl true)) + z₁ ∧
    ∀ i, T (.inr i) = slice G (w (.inr i))

/-- For a fixed quotient solution, both residual slices range independently
over the corresponding affine cosets of the same ordinary matrix span. -/
theorem fits_iff {T : Sum Bool I → V} {G : L → V} {q : I → L → F}
    (hq : ∀ i, T (.inr i) = slice G (q i)) (z₀ z₁ : V) :
    Fits T G q z₀ z₁ ↔
      T (.inl false) - z₀ ∈ ordinarySpan (F := F) G ∧
      T (.inl true) - z₁ ∈ ordinarySpan (F := F) G := by
  simp only [ordinarySpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨w, _, h₀, h₁, _⟩
    exact ⟨⟨w (.inl false), (eq_sub_iff_add_eq.mpr h₀.symm)⟩,
      ⟨w (.inl true), (eq_sub_iff_add_eq.mpr h₁.symm)⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    let w : Sum Bool I → L → F
      | .inl false => u
      | .inl true => v
      | .inr i => q i
    exact ⟨w, fun _ => rfl, (eq_sub_iff_add_eq.mp hu).symm,
      (eq_sub_iff_add_eq.mp hv).symm, hq⟩

end Slices

/-- A fixed center admits a tangent completion exactly when its pure slice
has the correct ordinary coset and its transverse slice lies in the sum of
the ordinary span and the tangent space. -/
theorem lift_iff [Fintype L] {T : Sum Bool I → Mat F J K} {G : L → Mat F J K}
    {q : I → L → F} (hq : ∀ i, T (.inr i) = slice G (q i))
    (b : J → F) (c : K → F) :
    (∃ (dc : K → F) (db : J → F), Fits T G q (outer b c) (outer b dc + outer db c)) ↔
      T (.inl false) - outer b c ∈ ordinarySpan (F := F) G ∧
      T (.inl true) ∈ ordinarySpan (F := F) G ⊔ tangent b c := by
  constructor
  · rintro ⟨dc, db, h⟩
    obtain ⟨center, transverse⟩ := (fits_iff hq _ _).mp h
    exact ⟨center, Submodule.mem_sup.mpr ⟨_, transverse, _,
      mem_tangent.mpr ⟨dc, db, rfl⟩, sub_add_cancel _ _⟩⟩
  · rintro ⟨center, h⟩
    obtain ⟨s, hs, z, hz, he⟩ := Submodule.mem_sup.mp h
    obtain ⟨dc, db, rfl⟩ := mem_tangent.mp hz
    exact ⟨dc, db, (fits_iff hq _ _).mpr ⟨center, (eq_sub_iff_add_eq.mpr he) ▸ hs⟩⟩

/-- Once the pure slice has a center, adding it to the transverse slice does
not change the test. Over the binary field this exchanges the two possible
complementary nonzero functionals. -/
theorem change_transverse {G : L → Mat F J K} {x y : Mat F J K}
    {b : J → F} {c : K → F} (hy : y - outer b c ∈ ordinarySpan (F := F) G) :
    x + y ∈ ordinarySpan (F := F) G ⊔ tangent b c ↔
      x ∈ ordinarySpan (F := F) G ⊔ tangent b c := by
  let P := ordinarySpan (F := F) G ⊔ tangent b c
  have hc : outer b c ∈ tangent b c :=
    (le_sup_left : LinearMap.range (fixLeft b) ≤ tangent b c) ⟨c, rfl⟩
  have h : y ∈ P :=
    Submodule.mem_sup.mpr ⟨_, hy, _, hc, sub_add_cancel _ _⟩
  constructor
  · intro hxy
    simpa using P.sub_mem hxy h
  · exact fun hx => P.add_mem hx h

/-- Comparing a proposed center and the pure slice on all probes that kill the
ordinary generators is equivalent to the pure-slice coset test. -/
theorem center_probes_iff {G : L → Mat F J K} {y : Mat F J K}
    {b : J → F} {c : K → F} :
    y - outer b c ∈ ordinarySpan (F := F) G ↔
      ∀ φ : Mat F J K →ₗ[F] F, (∀ l, φ (G l) = 0) → φ y = φ (outer b c) := by
  constructor
  · intro hy φ hφ
    have h : ordinarySpan (F := F) G ≤ LinearMap.ker φ :=
      Submodule.span_le.mpr (fun _ ⟨l, e⟩ => e ▸ hφ l)
    have hz : φ (y - outer b c) = 0 := h hy
    exact sub_eq_zero.mp ((map_sub φ _ _) ▸ hz)
  · intro hall
    by_contra hn
    obtain ⟨φ, hφ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn inferInstance
    have h : ordinarySpan (F := F) G ≤ LinearMap.ker φ :=
      Submodule.map_le_iff_le_comap.mp hz.le
    have he := hall φ (fun l => h (Submodule.subset_span ⟨l, rfl⟩))
    exact hφ (by rw [map_sub, he, sub_self])

/-- Separation by a linear functional is a complete certificate for failure
of the transverse test at a proposed center, over any field. -/
theorem dual_obstruction_iff {G : L → Mat F J K} {z : Mat F J K}
    {b : J → F} {c : K → F} :
    z ∉ ordinarySpan (F := F) G ⊔ tangent b c ↔
      ∃ φ : Mat F J K →ₗ[F] F, φ z ≠ 0 ∧ (∀ l, φ (G l) = 0) ∧
        (∀ dc, φ (outer b dc) = 0) ∧ ∀ db, φ (outer db c) = 0 := by
  have below (φ : Mat F J K →ₗ[F] F) :
      ordinarySpan (F := F) G ⊔ tangent b c ≤ LinearMap.ker φ ↔
        (∀ l, φ (G l) = 0) ∧ (∀ dc, φ (outer b dc) = 0) ∧
        ∀ db, φ (outer db c) = 0 := by
    simp only [sup_le_iff, ordinarySpan, Submodule.span_le, tangent]
    constructor
    · rintro ⟨h, hb, hc⟩
      exact ⟨fun l => h ⟨l, rfl⟩, fun dc => hb ⟨dc, rfl⟩, fun db => hc ⟨db, rfl⟩⟩
    · rintro ⟨h, hb, hc⟩
      exact ⟨fun _ ⟨l, e⟩ => e ▸ h l,
        fun _ ⟨dc, e⟩ => e ▸ hb dc, fun _ ⟨db, e⟩ => e ▸ hc db⟩
  constructor
  · intro h
    obtain ⟨φ, hφ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_nmem h inferInstance
    exact ⟨φ, hφ, (below φ).mp (Submodule.map_le_iff_le_comap.mp hz.le)⟩
  · rintro ⟨φ, hφ, h⟩ hz
    exact hφ ((below φ).mpr h hz)

#print axioms mem_tangent
#print axioms fits_iff
#print axioms lift_iff
#print axioms change_transverse
#print axioms center_probes_iff
#print axioms dual_obstruction_iff
end TangentQuotientLift
