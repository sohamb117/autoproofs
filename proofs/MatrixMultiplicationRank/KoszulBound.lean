import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

namespace KoszulBound
open Matrix Module
variable {F : Type*} [Field F]

abbrev Tensor (F : Type*) := Fin 4 → Fin 9 → Fin 9 → F
structure Minor where
  lo : Fin 25 → Fin 4
  hi : Fin 25 → Fin 4
  row : Fin 25 → Fin 9
  axis : Fin 25 → Fin 4
  col : Fin 25 → Fin 9

def flat {R : Type*} [AddGroup R] (m : Minor) (T : Tensor R) : Matrix (Fin 25) (Fin 25) R :=
  fun i j => (if m.hi i = m.axis j then T (m.lo i) (m.col j) (m.row i) else 0) -
    (if m.lo i = m.axis j then T (m.hi i) (m.col j) (m.row i) else 0)

def left (m : Minor) (a : Fin 4 → F) (c : Fin 9 → F) : Matrix (Fin 25) (Fin 4) F :=
  fun i j => (if m.hi i = j then a (m.lo i)*c (m.row i) else 0) -
    (if m.lo i = j then a (m.hi i)*c (m.row i) else 0)

def right (m : Minor) (b : Fin 9 → F) : Matrix (Fin 4) (Fin 25) F :=
  fun i j => if i = m.axis j then b (m.col j) else 0

theorem pure_factor (m : Minor) (a : Fin 4 → F) (b c : Fin 9 → F) :
    flat m (fun i j k => a i * b j * c k) = left m a c * right m b := by
  ext i j
  simp only [Matrix.mul_apply, right, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, left, flat, sub_mul, ite_mul, zero_mul]
  ring_nf

theorem left_annihilates (m : Minor) (a : Fin 4 → F) (c : Fin 9 → F) :
    (left m a c).mulVecLin a = 0 := by
  funext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, left, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply]
  ring

theorem left_rank (m : Minor) (a : Fin 4 → F) (c : Fin 9 → F) : (left m a c).rank ≤ 3 := by
  by_cases ha : a=0
  · subst a
    have h : left m (0 : Fin 4 → F) c = 0 := by ext i j; simp [left]
    simp [h]
  · let k := LinearMap.ker (left m a c).mulVecLin
    have mem : a∈k := left_annihilates m a c
    have hn : k ≠ ⊥ := by
      intro h
      apply ha
      simpa [h] using mem
    have pos : 0 < finrank F k := Nat.pos_of_ne_zero (fun h => hn (Submodule.finrank_eq_zero.mp h))
    have dim := LinearMap.finrank_range_add_finrank_ker (left m a c).mulVecLin
    change (left m a c).rank + finrank F k = _ at dim
    simp only [Module.finrank_fin_fun] at dim
    omega

theorem rank_add_bound (P Q : Matrix (Fin 25) (Fin 25) F) :
    (P+Q).rank ≤ P.rank + Q.rank := by
  change finrank F _ ≤ finrank F _ + finrank F _
  rw [Matrix.mulVecLin_add]
  calc
    _ ≤ finrank F (LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin : Submodule F (Fin 25 → F)) := by
      apply Submodule.finrank_mono
      rintro _ ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

theorem flatten_bound {r : Nat} (m : Minor) (T : Tensor F)
    (a : Fin r → Fin 4 → F) (b c : Fin r → Fin 9 → F)
    (h : ∀ i j k, T i j k = ∑ t, a t i * b t j * c t k) :
    (flat m T).rank ≤ r*3 := by
  let P (t : Fin r) := left m (a t) (c t) * right m (b t)
  have each (t : Fin r) : (P t).rank ≤ 3 :=
    (Matrix.rank_mul_le_left _ _).trans (left_rank m _ _)
  have decomp : flat m T = ∑ t, P t := by
    ext i j
    simp only [P, ← pure_factor, Matrix.sum_apply, flat, h, ← Finset.sum_sub_distrib]
    split <;> split <;> simp_all
  rw [decomp]
  have hs (s : Finset (Fin r)) : (∑ t ∈ s, P t).rank ≤ s.card*3 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s ht ih =>
      rw [Finset.sum_insert ht,Finset.card_insert_of_not_mem ht]
      have bnd := (rank_add_bound (P t) (∑ x ∈ s, P x)).trans (add_le_add (each t) ih)
      omega
  simpa using hs Finset.univ

theorem no_eight_of_det (m : Minor) (T : Tensor F) (hn : (flat m T).det ≠ 0) :
    ¬ ∃ (a : Fin 8 → Fin 4 → F) (b c : Fin 8 → Fin 9 → F),
      ∀ i j k, T i j k = ∑ t, a t i*b t j*c t k := by
  rintro ⟨a,b,c,h⟩
  have upper := flatten_bound m T a b c h
  have full := Matrix.rank_of_isUnit (flat m T) ((flat m T).isUnit_iff_isUnit_det.mpr hn.isUnit)
  simp at full
  omega

#print axioms no_eight_of_det

def eightSet : Set (Tensor F) := { T | ∃ (a : Fin 8 → Fin 4 → F) (b c : Fin 8 → Fin 9 → F),
    ∀ i j k, T i j k = ∑ t, a t i*b t j*c t k }

theorem outside_closure [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    (m : Minor) (T : Tensor F) (hn : (flat m T).det ≠ 0) : T ∉ closure (eightSet (F:=F)) := by
  let Z : Set (Tensor F) := {X | (flat m X).det=0}
  have hflat : Continuous (flat (R:=F) m) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [flat]
    split <;> split <;> fun_prop
  have closed : IsClosed Z := isClosed_eq hflat.matrix_det continuous_const
  have subset : eightSet (F:=F) ⊆ Z := by
    intro X hX
    by_contra h
    exact no_eight_of_det m X h hX
  exact fun hT => hn (closure_minimal subset closed hT)

#print axioms outside_closure

abbrev Full (R : Type*) := Fin 9 → Fin 9 → Fin 9 → R

def project {R : Type*} [CommRing R] (P : Fin 4 → Fin 9 → R) (X : Full R) : Tensor R :=
  fun i j k => ∑ l, P i l * X l j k

def fullEightSet : Set (Full F) := { T | ∃ (a b c : Fin 8 → Fin 9 → F),
    ∀ i j k, T i j k = ∑ t, a t i*b t j*c t k }

theorem project_maps (P : Fin 4 → Fin 9 → F) : Set.MapsTo (project P) fullEightSet eightSet := by
  rintro X ⟨a,b,c,h⟩
  refine ⟨fun t i=>∑ l, P i l * a t l,b,c,?_⟩
  intro i j k
  simp only [project,h,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem original_outside [TopologicalSpace F] [IsTopologicalRing F] (P : Fin 4 → Fin 9 → F)
    (X : Full F) (h : project P X ∉ closure eightSet) : X ∉ closure fullEightSet := by
  have hc : Continuous (project P) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    unfold project
    fun_prop
  exact fun hx => h ((project_maps P).closure hc hx)

#print axioms original_outside
end KoszulBound
