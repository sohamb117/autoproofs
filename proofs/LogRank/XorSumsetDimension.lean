import proofs.LogRank.XorCoverProtocol
import Mathlib.Algebra.Algebra.Operations

/-! The real span of the signed rows in a repeated XOR sumset has dimension at
most the corresponding power of the dimension of the original sign space. -/

namespace LogRank.XorCoverProtocol

open scoped Pointwise

/-- Products of a basis span the pointwise power of a subspace. -/
theorem finrank_pow_le {Y : Type*} [Fintype Y] (W : Submodule ℝ (Y → ℝ)) (t : ℕ) :
    Module.finrank ℝ ↥(W ^ t : Submodule ℝ (Y → ℝ)) ≤ (Module.finrank ℝ W) ^ t := by
  classical
  let b := Module.finBasis ℝ W
  let B := Finset.univ.image (W.subtype ∘ b)
  have spanB : Submodule.span ℝ (↑B : Set (Y → ℝ)) = W := by
    have e : (↑B : Set (Y → ℝ)) = Set.range (W.subtype ∘ b) := by
      simp [B, Function.comp_def]
    rw [e, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have sizeB : B.card ≤ Module.finrank ℝ W := by
    simpa [B, b] using (Finset.card_image_le (s := Finset.univ) (f := W.subtype ∘ b))
  calc Module.finrank ℝ ↥(W ^ t : Submodule ℝ (Y → ℝ))
         = Module.finrank ℝ (Submodule.span ℝ (↑(B ^ t) : Set (Y → ℝ))) := by
             rw [Finset.coe_pow, ← Submodule.span_pow, spanB]
       _ ≤ (B ^ t).card := finrank_span_finset_le_card _
       _ ≤ B.card ^ t := Finset.card_pow_le
       _ ≤ (Module.finrank ℝ W)^t := Nat.pow_le_pow_left sizeB _

/-- The signs turn an exact t-fold sum of Boolean row profiles into a product
of t elements of the original sign space. -/
theorem signs_mem_pow {Y : Type*} [Fintype Y] (S : Finset (Row Y))
    (W : Submodule ℝ (Y → ℝ)) (hS : ∀ a ∈ S, signs a ∈ W)
    (t : ℕ) {a : Row Y} (ha : a ∈ t • S) : signs a ∈ W ^ t := by
  classical
  induction t generalizing a with
  | zero =>
    have hz : a = 0 := by simpa using ha
    have e : signs (0 : Row Y) = 1 := by ext y; simp [signs, phase]
    rw [hz, e, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | succ t ih =>
    rw [succ_nsmul] at ha
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp ha
    have e : signs (u+v) = signs u * signs v := by
      funext y
      exact phase_add _ _
    rw [e,pow_succ]
    exact Submodule.mul_mem_mul (ih hu) (hS v hv)

/-- The two coordinate axes in the product of a finite additive group with itself. -/
def axes (V : Type*) [Fintype V] [DecidableEq V] [AddCommGroup V] : Finset (V × V) :=
  Finset.univ.image (fun v : V ↦ (v, 0)) ∪ Finset.univ.image (fun v : V ↦ (0, v))

/-- The first sumset of the axes fills the square, and every later doubling
leaves it full. The initial set has exactly twice the side length minus one. -/
theorem axes_growth (V : Type*) [Fintype V] [DecidableEq V] [AddCommGroup V] :
    (axes V).card + 1 = 2 * Fintype.card V ∧
    axes V + axes V = Finset.univ ∧
    (axes V + axes V) + (axes V + axes V) = Finset.univ := by
  let L := Finset.univ.image (fun v : V ↦ (v, (0 : V)))
  let R := Finset.univ.image (fun v : V ↦ ((0 : V), v))
  have inter : L ∩ R = {(0, 0)} := by
    ext p
    rcases p with ⟨x,y⟩
    simp [L,R,Prod.ext_iff, and_comm, eq_comm]
  have hL : L.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ]
  have hR : R.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_univ]
  have full : axes V + axes V = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨x,y⟩
    apply Finset.mem_add.mpr
    refine ⟨(x,0), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
      (0,y), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)), ?_⟩
    simp
  refine ⟨?_,full,?_⟩
  · have c := Finset.card_union_add_card_inter L R
    rw [inter, Finset.card_singleton, hL, hR] at c
    simpa [axes, L, R, two_mul] using c
  · apply Finset.eq_univ_of_forall
    intro p
    rw [full]
    exact Finset.mem_add.mpr ⟨p, Finset.mem_univ _, 0, Finset.mem_univ _, add_zero _⟩

/-- On two n-dimensional binary cubes, the initial doubling ratio exceeds
2^n / 2 while the doubling ratio at the next scale is exactly one. -/
theorem axes_cube_doubling (n : ℕ) :
    let A := axes (Fin n → Bit)
    2^n * A.card < 2*(A+A).card ∧ ((A+A)+(A+A)).card = (A+A).card := by
  let V := Fin n → Bit
  dsimp only
  have hv : Fintype.card V = 2^n := by simp [V, Bit, ZMod.card, Fintype.card_fun]
  obtain ⟨size,full,stable⟩ := axes_growth V
  rw [hv] at size
  have card : (axes V + axes V).card = 2^n * 2^n := by
    rw [full, Finset.card_univ, Fintype.card_prod, hv]
  constructor
  · calc 2^n * (axes V).card < 2^n * (2 * 2^n) :=
           Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
         _ = 2*(axes V + axes V).card := by rw [card]; ac_rfl
  · exact congrArg Finset.card (stable.trans full.symm)

end LogRank.XorCoverProtocol
