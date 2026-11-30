import proofs.LogRank.XorCoverProtocol
import Mathlib.Data.Finset.Powerset

/-! Distinct short subset sums force rapid growth on every sufficiently
large selection of the codewords, even if the ambient row set includes
additional vectors. -/

namespace LogRank.XorCoverProtocol

open scoped Pointwise

variable {I V : Type*} [AddCommMonoid V]

/-- Every subset of at most h codewords can be recovered from its sum. -/
def ShortSumInjective (w : I → V) (h : ℕ) : Prop :=
  ∀ U Z : Finset I, U.card ≤ h → Z.card ≤ h →
    (∑ i ∈ U, w i) = (∑ i ∈ Z, w i) → U = Z

private theorem sum_of_members {W : Type*} [AddCommMonoid W] [DecidableEq W]
    (S : Finset W) (f : I → W) (U : Finset I) (hf : ∀ i ∈ U, f i ∈ S) :
    (∑ i ∈ U, f i) ∈ U.card • S := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_not_mem hi, succ_nsmul']
    exact Finset.add_mem_add (hf i (Finset.mem_insert_self i U))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Select one element from each of d disjoint groups of L indices. -/
theorem grouped_choices_le_choose (T : Finset I) (d L : ℕ) (hL : d*L ≤ T.card) :
    L^d ≤ T.card.choose d := by
  classical
  let e : Fin d × Fin L ↪ T := (finProdFinEquiv.toEmbedding.trans
    (Fin.castLEEmb (by simpa using hL : d*L ≤ Fintype.card T))).trans
      (Fintype.equivFin T).symm.toEmbedding
  let put (x : Fin d → Fin L) : Fin d ↪ I :=
    { toFun := fun i ↦ (e (i,x i)).val
      inj' := fun i j eqn ↦ congrArg Prod.fst (e.injective (Subtype.ext eqn)) }
  let pick (x : Fin d → Fin L) : Finset I := Finset.univ.map (put x)
  have hp (x : Fin d → Fin L) : pick x ∈ T.powersetCard d := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      exact (e (i,x i)).property
    · simp [pick]
  have inj : Function.Injective pick := by
    intro u v h
    funext i
    have hi : put u i ∈ pick v := h ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
    have pair : (j,v j) = (i,u i) := e.injective (Subtype.ext hj)
    have eqn : j = i := congrArg Prod.fst pair
    subst j
    exact (congrArg Prod.snd pair).symm
  let F (x : Fin d → Fin L) : T.powersetCard d := ⟨pick x, hp x⟩
  have hF : Function.Injective F := fun _ _ hx ↦ inj (congrArg Subtype.val hx)
  simpa [Fintype.card_fun, Finset.card_powersetCard] using Fintype.card_le_of_injective F hF

variable [DecidableEq V]

/-- The injective codeword sums on d-element subsets all occur in the d-fold
sumset of any ambient set containing the selected codewords. -/
theorem subsets_le_sumset (w : I → V) {h : ℕ} (hw : ShortSumInjective w h)
    (T : Finset I) (A : Finset V) (ha : T.image w ⊆ A) (d : ℕ) (hd : d ≤ h) :
    T.card.choose d ≤ (d • insert 0 A).card := by
  classical
  let family := T.powersetCard d
  let value (u : family) := ∑ i ∈ u.val, w i
  have size (u : family) : u.val.card = d := (Finset.mem_powersetCard.mp u.property).2
  have mem (u : family) : value u ∈ d • insert 0 A := by
    rw [← size u]
    apply sum_of_members
    intro i hi
    exact Finset.mem_insert_of_mem (ha (Finset.mem_image_of_mem _ ((Finset.mem_powersetCard.mp u.property).1 hi)))
  let F (u : family) : ↥(d • insert 0 A) := ⟨value u,mem u⟩
  have inj : Function.Injective F := by
    intro u z eqn
    exact Subtype.ext (hw u.val z.val ((size u).le.trans hd) ((size z).le.trans hd)
      (congrArg Subtype.val eqn))
  simpa [family, Finset.card_powersetCard] using Fintype.card_le_of_injective F inj

theorem hereditary_doubling_lower (w : I → V) {h : ℕ} (hw : ShortSumInjective w h)
    (T : Finset I) (A : Finset V) (ha : T.image w ⊆ A) (t L : ℕ)
    (ht : 2*t ≤ h) (hL : 2*t*L ≤ T.card) :
    L^(2*t) ≤ ((t • insert 0 A) + (t • insert 0 A)).card := by
  have h := (grouped_choices_le_choose T (2*t) L hL).trans (subsets_le_sumset w hw T A ha _ ht)
  simpa only [two_mul, add_nsmul] using h

/-- Counting ordered t-tuples gives the complementary upper bound. -/
theorem padded_sumset_upper (A : Finset V) (t : ℕ) :
    (t • insert 0 A).card ≤ (A.card+1)^t :=
  Finset.card_nsmul_le.trans (Nat.pow_le_pow_left (Finset.card_insert_le _ _) t)

end LogRank.XorCoverProtocol
