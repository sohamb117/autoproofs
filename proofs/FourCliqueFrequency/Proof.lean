import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation

namespace Autoproofs.UniversalJoin

abbrev V := Fin 13
abbrev E := Fin 6
/-- Join of the 5-vertex path on 0..4 with the 8-clique on 5..12. -/
def Adj (x y : V) : Prop := x ≠ y ∧
  (5 ≤ x.val ∨ 5 ≤ y.val ∨ x.val + 1 = y.val ∨ y.val + 1 = x.val)
instance : DecidableRel Adj := fun x y => by unfold Adj; infer_instance

theorem simple : (∀ x, ¬Adj x x) ∧ (∀ x y, Adj x y ↔ Adj y x) := by decide
theorem connected : ∀ x : V, x = 5 ∨ Adj x 5 := by decide

def ends : E → V × V := ![(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)]

/-- A complete irredundant enumeration of the edges of the complement. -/
theorem complementEdges : (∀ x y : V, (x ≠ y ∧ ¬Adj x y) ↔
    ∃ e : E, ends e = (x,y) ∨ ends e = (y,x)) ∧
    (∀ e f : E, ends e = ends f → e = f) ∧
    (∀ e : E, (ends e).1 < (ends e).2) := by decide +kernel

def Matching (F : Finset E) : Prop := ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
  (ends e).1 ≠ (ends f).1 ∧ (ends e).1 ≠ (ends f).2 ∧
  (ends e).2 ≠ (ends f).1 ∧ (ends e).2 ≠ (ends f).2
instance (F : Finset E) : Decidable (Matching F) := by unfold Matching; infer_instance

def ComplementMatchingNumber (m : Nat) :=
  (∃ F, Matching F ∧ F.card = m) ∧ ∀ F, Matching F → F.card ≤ m

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem matchingTwo : ComplementMatchingNumber 2 := by
  constructor
  · exact ⟨{0,3}, by decide, by decide⟩
  · decide +kernel

/-- A four-clique through x has a unique increasing triple of remaining vertices. -/
def cliqueCount (x : V) : Nat :=
  ((List.finRange 13).map fun a =>
    ((List.finRange 13).map fun b =>
      (List.finRange 13).countP fun c => decide (a < b ∧ b < c ∧
        Adj x a ∧ Adj x b ∧ Adj x c ∧ Adj a b ∧ Adj a c ∧ Adj b c)).sum).sum

def counts : V → Nat := ![84, 112, 112, 112, 84, 168, 168, 168, 168, 168, 168, 168, 168]
def maxFrequency : Nat :=
  (Finset.univ.filter fun x : V => ∀ y, counts y ≤ counts x).card
theorem count_table : ∀ x, cliqueCount x = counts x := by decide +kernel
theorem freq : maxFrequency = 8 := by decide +kernel

def Total (D : Finset V) : Prop := ∀ x, ∃ y ∈ D, Adj x y
instance (D : Finset V) : Decidable (Total D) := by unfold Total; infer_instance
def MinimalTotal (D : Finset V) : Prop := Total D ∧ ∀ T : Finset V, T ⊆ D → Total T → D ⊆ T
def WellTotal : Prop := ∀ D, MinimalTotal D → ∀ T, Total T → D.card ≤ T.card

theorem violates : ¬WellTotal := by
  intro h
  let big : Finset V := {1,2,3}
  let small : Finset V := {5,6}
  have hb : MinimalTotal big := by
    refine ⟨by decide, ?_⟩
    intro T hT ht x hx
    have privateNeighbor : ∀ u ∈ big, ∃ v : V, ∀ w ∈ big, Adj v w → w = u := by decide
    obtain ⟨v, hv⟩ := privateNeighbor x hx
    obtain ⟨w, hw, haw⟩ := ht v
    exact hv w (hT hw) haw ▸ hw
  have bad := h big hb small (by decide)
  have hlt : small.card < big.card := by decide
  omega

theorem conjecture_328_false :
    ∃ m, ComplementMatchingNumber m ∧
      4*m ≤ (Finset.univ.filter fun x : V => ∀ y, cliqueCount y ≤ cliqueCount x).card ∧
      ¬WellTotal := by
  refine ⟨2, matchingTwo, ?_, violates⟩
  simp only [count_table]
  change 8 ≤ maxFrequency
  rw [freq]

end Autoproofs.UniversalJoin
