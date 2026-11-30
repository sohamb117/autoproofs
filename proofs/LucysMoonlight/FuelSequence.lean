import proofs.LucysMoonlight.WeightedForest

/-!
# Padded binary fuel sequence and actual phase boundaries

Original forest labels are doubled; a cost-two main step visits one odd
helper before its next original node. This defines one sequence indexed by
fuel. Every index is a main code boundary or its single helper, and the next
sequence label classifies the actual boundary transition from that fuel.
The theorem does not compute a prescribed large-index label, establish that
a zero excursion terminates, or decide the blank machine's behavior.
-/

namespace Autoproofs.LucysMoonlight.FuelSequence
open WeightedForest

/-- The total padded successor. Odd helpers over residue-zero parents are
unused by the sequence; the decomposition below excludes those inputs. -/
def successor (x : Nat) : Nat :=
  if x%2=0 then
    if (x/2)%3=0 then 2*next (x/2) else x+1
  else 2*next (x/2)

def label : Nat → Nat
  | 0 => 2
  | a+1 => successor (label a)

theorem successor_even (m : Nat) :
    successor (2*m)=if m%3=0 then 2*next m else 2*m+1 := by
  have hp : (2*m)%2=0 := by omega
  have hd : (2*m)/2=m := by omega
  simp [successor,hp,hd]

theorem successor_odd (m : Nat) : successor (2*m+1)=2*next m := by
  have hp : (2*m+1)%2≠0 := by omega
  have hd : (2*m+1)/2=m := by omega
  simp [successor,hp,hd]

theorem weight_step (j : Nat) :
    phaseWeight (j+1)=phaseWeight j+(if iterate j 1%3=0 then 1 else 2) := by
  simp only [phaseWeight,universal_decode,half_cost,decode_mod_three]

/-- Every fuel position is either an original main node or its permitted
cost-two helper. This is a statement about all finite fuel indices. -/
theorem label_decomposition (a : Nat) :
    ∃ j, (a=phaseWeight j ∧ label a=2*iterate j 1) ∨
      (a=phaseWeight j+1 ∧ iterate j 1%3≠0 ∧ label a=2*iterate j 1+1) := by
  induction a with
  | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
  | succ a ih =>
    obtain ⟨j,h⟩ := ih
    rcases h with ⟨ha,hl⟩ | ⟨ha,hm,hl⟩
    · by_cases hm : iterate j 1%3=0
      · refine ⟨j+1,Or.inl ⟨?_,?_⟩⟩
        · rw [weight_step,if_pos hm]
          omega
        · simp only [label,hl,successor_even,if_pos hm,iterate]
      · refine ⟨j,Or.inr ⟨by omega,hm,?_⟩⟩
        simp only [label,hl,successor_even,if_neg hm]
    · refine ⟨j+1,Or.inl ⟨?_,?_⟩⟩
      · rw [weight_step,if_neg hm]
        omega
      · simp only [label,hl,successor_odd,iterate]

/-- Reading the next padded label as a phase-boundary output. This function
is connected to actual execution below only for labels from `label`. -/
def boundaryResult (J : Nat) : State :=
  if J%2=1 then some (0,4*successor J-11)
  else if J%4=0 then some (J,8) else none

theorem result_mod_zero (J : Nat) (h : J%4=0) :
    boundaryResult J=some (J,8) := by
  have hp : J%2≠1 := by omega
  simp [boundaryResult,hp,h]

theorem result_mod_two (J : Nat) (h : J%4=2) : boundaryResult J=none := by
  have hp : J%2≠1 := by omega
  have hz : J%4≠0 := by omega
  simp [boundaryResult,hp,hz]

theorem result_odd (J : Nat) (h : J%2=1) :
    boundaryResult J=some (0,4*successor J-11) := by
  simp [boundaryResult,h]

private theorem next_parity (m : Nat) :
    next m%2=if m%3=2 then 1 else 0 := by
  unfold next nextOffset
  repeat (first | split | omega)

theorem result_next (m : Nat) :
    boundaryResult (2*next m)=if m%3=2 then none else some (2*next m,8) := by
  have hp := next_parity m
  by_cases hm : m%3=2
  · rw [if_pos hm] at hp
    rw [result_mod_two _ (by omega),if_pos hm]
  · rw [if_neg hm] at hp
    rw [result_mod_zero _ (by omega),if_neg hm]

theorem result_helper (m : Nat) :
    boundaryResult (2*m+1)=some (0,8*next m-11) := by
  rw [result_odd _ (by omega),successor_odd]
  have he : 4*(2*next m)-11=8*next m-11 := by omega
  rw [he]

/-- The original-node position has zero remaining fuel at the boundary. -/
theorem zero_boundary (m : Nat) :
    step (some (0,2*decode m))=boundaryResult (successor (2*m)) := by
  rw [successor_even]
  by_cases hm : m%3=0
  · rw [if_pos hm,result_next,if_neg (by omega : m%3≠2)]
    exact immediate_reset_label 0 m (Or.inl ⟨rfl,hm⟩)
  · rw [if_neg hm,result_helper,zero_entry_label m hm]
    have hg := child_gt_parent m (next m) (selected_child m)
    have he : 8*(next m-1)-3=8*next m-11 := by omega
    rw [he]

/-- A reachable helper has one remaining unit of fuel and a cost-two
parent. It either resets or halts according to that parent's residue. -/
theorem helper_boundary (m : Nat) (hm : m%3≠0) :
    step (some (1,2*decode m))=boundaryResult (successor (2*m+1)) := by
  rw [successor_odd,result_next]
  by_cases htwo : m%3=2
  · rw [if_pos htwo]
    have hd := decode_mod_three m
    have hb : (2*decode m)%3=1 := by omega
    simp [step,hb]
  · rw [if_neg htwo]
    have hone : m%3=1 := by omega
    exact immediate_reset_label 1 m (Or.inr ⟨rfl,hone⟩)

/-- For every starting fuel, the next padded label describes the actual
output after the appropriate main prefix and one boundary macro step.
An odd output describes the first zero update, not a completed reset. -/
theorem phase_boundary (a : Nat) :
    ∃ j, run (j+1) (some (a,8))=boundaryResult (label (a+1)) := by
  obtain ⟨j,h⟩ := label_decomposition a
  refine ⟨j,?_⟩
  rcases h with ⟨ha,hl⟩ | ⟨ha,hm,hl⟩
  · have hw : phaseWeight j ≤ a := by omega
    rw [run_add,main_prefix j a hw,run_one,universal_decode]
    have he : a-phaseWeight j=0 := by omega
    rw [he]
    simp only [label,hl]
    exact zero_boundary (iterate j 1)
  · have hw : phaseWeight j ≤ a := by omega
    rw [run_add,main_prefix j a hw,run_one,universal_decode]
    have he : a-phaseWeight j=1 := by omega
    rw [he]
    simp only [label,hl]
    exact helper_boundary (iterate j 1) hm

theorem reset_of_mod_four (a : Nat) (h : label (a+1)%4=0) :
    ∃ j, run (j+1) (some (a,8))=some (label (a+1),8) := by
  obtain ⟨j,hj⟩ := phase_boundary a
  exact ⟨j,hj.trans (result_mod_zero _ h)⟩

theorem halt_of_mod_four (a : Nat) (h : label (a+1)%4=2) :
    ∃ j, run (j+1) (some (a,8))=none := by
  obtain ⟨j,hj⟩ := phase_boundary a
  exact ⟨j,hj.trans (result_mod_two _ h)⟩

theorem zero_of_odd (a : Nat) (h : label (a+1)%2=1) :
    ∃ j, run (j+1) (some (a,8))=some (0,4*successor (label (a+1))-11) := by
  obtain ⟨j,hj⟩ := phase_boundary a
  exact ⟨j,hj.trans (result_odd _ h)⟩

#print axioms label_decomposition
#print axioms zero_boundary
#print axioms helper_boundary
#print axioms phase_boundary
#print axioms reset_of_mod_four
#print axioms halt_of_mod_four
#print axioms zero_of_odd

end Autoproofs.LucysMoonlight.FuelSequence
