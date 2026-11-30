import proofs.LucysMoonlight.Structure

/-!
# Weighted tree identities and the universal main subtree

The parent map contracts the balanced main counter. Its interaction with the
fuel cost gives an exact boundary identity, and an immediate reset places the
new boundary just after the next balanced main point. These are local facts;
the universal main orbit is also confined to one rooted subtree. No reset
closure or halting rank is asserted.
-/
namespace Autoproofs.LucysMoonlight.WeightedTree

/-- Parent coordinate for the rational branching ratio eight thirds. -/
def parent (y : Nat) : Nat := 3*y/8

/-- Main fuel cost expressed in the balanced coordinate `x=n+4`. -/
def cost (x : Nat) : Nat := if x%3=1 then 1 else 2

theorem cost_matches_main (n : Nat) : cost (n+4) = mainCost (2*n) := by
  rw [half_cost]
  unfold cost
  repeat (first | split | omega)

/-- A cost-two main output is a child of `x`; a cost-one output is a child
of `x-2`. The lower bound avoids truncated subtraction at unused inputs. -/
theorem parent_step_cases (x : Nat) (hx : 4 ≤ x) :
    parent (balancedStep x) = if x%3=1 then x-2 else x := by
  unfold parent balancedStep
  repeat (first | split | omega)

/-- A subtraction-free form of the local parent/cost relation. -/
theorem parent_step (x : Nat) (hx : 4 ≤ x) :
    parent (balancedStep x)+4 = x+2*cost x := by
  rw [parent_step_cases x hx]
  unfold cost
  split <;> omega

/-- The active counter is projected to its parent while the remaining fuel
stays at its current scale. This is not a contraction of the whole boundary. -/
theorem funded_boundary (a x : Nat) (hx : 4 ≤ x) (ha : cost x ≤ a) :
    parent (balancedStep x)+2*(a-cost x)+4 = x+2*a := by
  have h := parent_step x hx
  omega

/-- At either immediate reset, the new checkpoint boundary is the successor
of the next balanced main point. This includes the actual reset transition. -/
theorem immediate_reset_boundary (a x : Nat) (hx : 4 ≤ x)
    (h : (a=0 ∧ x%3=1) ∨ (a=1 ∧ x%3=2)) :
    ∃ A, step (some (a,2*(x-4))) = some (A,8) ∧
      8+2*A = balancedStep x+1 := by
  have hn : (a=0 ∧ (x-4)%3=0) ∨ (a=1 ∧ (x-4)%3=1) := by
    rcases h with ⟨ha,hr⟩ | ⟨ha,hr⟩
    · exact Or.inl ⟨ha,by omega⟩
    · exact Or.inr ⟨ha,by omega⟩
  obtain ⟨A,hstep,hA⟩ := direct_reset a (x-4) hn
  have hc := balanced_conjugacy (x-4)
  have he : x-4+4=x := by omega
  rw [he] at hc
  exact ⟨A,hstep,by omega⟩

/-- Repeated parent projection; the recursion applies the nearest parent first. -/
def parentIter : Nat → Nat → Nat
  | 0, x => x
  | j+1, x => parentIter j (parent x)

theorem parent_mono {x y : Nat} (h : x ≤ y) : parent x ≤ parent y := by
  unfold parent
  omega

theorem parentIter_mono (j : Nat) {x y : Nat} (h : x ≤ y) :
    parentIter j x ≤ parentIter j y := by
  induction j generalizing x y with
  | zero => exact h
  | succ j ih => exact ih (parent_mono h)

/-- Both projected ends of the new width-three buffer remain inside the old
buffer. This holds for every balanced input at least four. -/
theorem step_buffer_bounds (x : Nat) (hx : 4 ≤ x) :
    x-3 ≤ parent (balancedStep x-3) ∧ parent (balancedStep x) ≤ x := by
  constructor
  · unfold parent balancedStep
    repeat (first | split | omega)
  · rw [parent_step_cases x hx]
    split <;> omega

/-- A whole width-three interval with a common ancestor remains such an
interval after the main update and one further level of parent projection. -/
theorem propagate_ancestor_buffer (j x root : Nat) (hx : 4 ≤ x)
    (hlo : parentIter j (x-3) = root) (hhi : parentIter j x = root) :
    parentIter (j+1) (balancedStep x-3) = root ∧
      parentIter (j+1) (balancedStep x) = root := by
  obtain ⟨hl,hr⟩ := step_buffer_bounds x hx
  have hm : parent (balancedStep x-3) ≤ parent (balancedStep x) :=
    parent_mono (Nat.sub_le _ _)
  constructor
  · change parentIter j (parent (balancedStep x-3)) = root
    have ha := parentIter_mono j hl
    have hb := parentIter_mono j (Nat.le_trans hm hr)
    rw [hlo] at ha
    rw [hhi] at hb
    omega
  · change parentIter j (parent (balancedStep x)) = root
    have ha := parentIter_mono j (Nat.le_trans hl hm)
    have hb := parentIter_mono j hr
    rw [hlo] at ha
    rw [hhi] at hb
    omega

/-- From depth two onward, the universal main point and the three preceding
integer labels all have ancestor eight at the corresponding depth. -/
theorem universal_ancestor_buffer (j : Nat) :
    parentIter (j+2) (halfRun (j+2) 4+4-3) = 8 ∧
      parentIter (j+2) (halfRun (j+2) 4+4) = 8 := by
  induction j with
  | zero => constructor <;> rfl
  | succ j ih =>
    have hj : j+1+2 = (j+2)+1 := by omega
    rw [hj]
    change parentIter ((j+2)+1) (halfStep (halfRun (j+2) 4)+4-3) = 8 ∧
      parentIter ((j+2)+1) (halfStep (halfRun (j+2) 4)+4) = 8
    rw [balanced_conjugacy]
    exact propagate_ancestor_buffer (j+2) (halfRun (j+2) 4+4) 8
      (by omega) ih.1 ih.2

/-- The universal balanced main orbit lies in the subtree rooted at eight.
This positive structural invariant does not select the next fuel boundary. -/
theorem universal_subtree (j : Nat) :
    parentIter j (halfRun j 4+4) = 8 := by
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j => exact (universal_ancestor_buffer j).2

#print axioms cost_matches_main
#print axioms parent_step_cases
#print axioms parent_step
#print axioms funded_boundary
#print axioms immediate_reset_boundary
#print axioms parentIter_mono
#print axioms step_buffer_bounds
#print axioms propagate_ancestor_buffer
#print axioms universal_ancestor_buffer
#print axioms universal_subtree
end Autoproofs.LucysMoonlight.WeightedTree
