import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Equiv.Basic

namespace Autoproofs.Young

inductive Node
  | start
  | pair (left right : ℤ)
  deriving DecidableEq, Repr

def carries : Node → ℤ × ℤ
  | .start => (0,0)
  | .pair u v => (u,v)

def transpose : Node → Node
  | .start => .start
  | .pair u v => .pair v u

/-- Kendrick's paired column equations. At the starting node both digits are nonzero. -/
def Raw (g k : ℤ) (i : Node) : Node → Prop
  | .start => False
  | .pair s t =>
    0 ≤ s ∧ s < k ∧ 0 ≤ t ∧ t < k ∧
    ∃ x y : ℤ, 0 ≤ x ∧ x < g ∧ 0 ≤ y ∧ y < g ∧
      k*y + (carries i).2 = x + g*t ∧ k*x + s = y + g*(carries i).1 ∧
      (i = .start → 0 < x ∧ 0 < y)

inductive Walk {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl (x) : Walk R x x
  | snoc {x y z} : Walk R x y → R y z → Walk R x z

def EvenPivot : Node → Prop
  | .start => False
  | .pair u v => u = v

def OddPivot (g k : ℤ) (u : Node) := u ≠ .start ∧ Raw g k u (transpose u)

def Live (g k : ℤ) (v : Node) :=
  Walk (Raw g k) .start v ∧ ∃ w, Walk (Raw g k) v w ∧ (EvenPivot w ∨ OddPivot g k w)

abbrev Vertex (g k : ℤ) := {v : Node // Live g k v}

/-- Isomorphism of the trimmed directed graphs, preserving both sorts of pivots (Definition 7). -/
structure Iso (g k h l : ℤ) where
  map : Vertex g k ≃ Vertex h l
  edge : ∀ v w, Raw g k v.val w.val ↔ Raw h l (map v).val (map w).val
  even : ∀ v, EvenPivot v.val ↔ EvenPivot (map v).val
  odd : ∀ v, OddPivot g k v.val ↔ OddPivot h l (map v).val

theorem Walk.map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (step : ∀ {i j}, R i j → S (f i) (f j)) {x y} (w : Walk R x y) : Walk S (f x) (f y) := by
  induction w with
  | refl => exact .refl _
  | snoc h e ih => exact .snoc ih (step e)

end Autoproofs.Young
