import proofs.LucysMoonlight.ResetInverse

/-!
# A weighted forest for the universal main orbit

Compress the two octal output classes into consecutive labels. The resulting
main recurrence chooses a child in an explicit two-root forest, and its fuel
cost is the number of other children. An immediate reset uses twice the next
label as fuel. The zero-phase entry, guarded updates and exit also have exact
auxiliary-label descriptions. No traversal equating that numeric prefix with the path's
weighted stopping position, and no halting or nonhalting conclusion, is asserted.
-/

namespace Autoproofs.LucysMoonlight.WeightedForest

/-- Decode consecutive labels into the two octal classes of half counters. -/
def decode (m : Nat) : Nat := 8*(m/2)+3+m%2

def nextOffset (r : Nat) : Nat :=
  if r=0 then 2 else if r=1 then 4 else if r=2 then 9
  else if r=3 then 8 else if r=4 then 14 else 15

/-- Main recurrence in the compressed labels. -/
def next (m : Nat) : Nat := 16*(m/6)+nextOffset (m%6)

def startOffset (r : Nat) : Nat :=
  if r=0 then 2 else if r=1 then 4 else if r=2 then 9
  else if r=3 then 7 else if r=4 then 12 else 15

/-- Child blocks are assigned in parent order 0,1,3,2,4,5 in each block. -/
def childStart (m : Nat) : Nat := 16*(m/6)+startOffset (m%6)

def arity (m : Nat) : Nat := if m%3=0 then 2 else 3

def Child (p c : Nat) : Prop := childStart p ≤ c ∧ c < childStart p+arity p

private theorem residues_six (m : Nat) :
    m%6=0 ∨ m%6=1 ∨ m%6=2 ∨ m%6=3 ∨ m%6=4 ∨ m%6=5 := by omega

theorem decode_mod_three (m : Nat) : decode m%3=m%3 := by
  unfold decode
  omega

/-- The compressed recurrence is conjugate to the actual main recurrence. -/
theorem decode_step (m : Nat) : halfStep (decode m)=decode (next m) := by
  rcases residues_six m with h | h | h | h | h | h
  all_goals unfold halfStep decode next nextOffset
  all_goals repeat (first | split | omega)

theorem cost_arity (m : Nat) : mainCost (2*decode m)=arity m-1 := by
  rw [half_cost, decode_mod_three]
  unfold arity
  split <;> rfl

/-- The selected main successor is one of this parent's children. -/
theorem selected_child (m : Nat) : Child m (next m) := by
  unfold Child
  constructor
  · unfold childStart startOffset next nextOffset
    repeat (first | split | omega)
  · unfold childStart startOffset next nextOffset arity
    repeat (first | split | omega)

/-- Every edge goes strictly forward; this also gives a binary growth bound. -/
theorem child_ge_twice_parent (p c : Nat) (h : Child p c) : 2*p+1 ≤ c := by
  rcases h with ⟨h,_⟩
  unfold childStart startOffset at h
  repeat (first | split at h | omega)

theorem child_gt_parent (p c : Nat) (h : Child p c) : p<c := by
  have := child_ge_twice_parent p c h
  omega

/-- The inverse block assignment. Inputs zero and one are the two roots. -/
def parent (c : Nat) : Nat :=
  6*((c-2)/16) +
    (if (c-2)%16<2 then 0 else if (c-2)%16<5 then 1
    else if (c-2)%16<7 then 3 else if (c-2)%16<10 then 2
    else if (c-2)%16<13 then 4 else 5)

theorem parent_of_child (p c : Nat) (h : Child p c) : parent c=p := by
  have hm : p%3=(p%6)%3 := by omega
  rcases residues_six p with hp | hp | hp | hp | hp | hp
  all_goals simp [Child,childStart,startOffset,arity,hm,hp] at h
  all_goals unfold parent
  all_goals repeat (first | split | omega)

/-- Every nonroot label belongs to a child block. -/
theorem has_parent (c : Nat) (hc : 2 ≤ c) : Child (parent c) c := by
  unfold parent
  split
  · simp [Child,childStart,startOffset,arity]
    split <;> constructor <;> omega
  · split
    · simp [Child,childStart,startOffset,arity]
      split <;> constructor <;> omega
    · split
      · simp [Child,childStart,startOffset,arity]
        split <;> constructor <;> omega
      · split
        · simp [Child,childStart,startOffset,arity]
          split <;> constructor <;> omega
        · split
          · simp [Child,childStart,startOffset,arity]
            split <;> constructor <;> omega
          · simp [Child,childStart,startOffset,arity]
            split <;> constructor <;> omega

/-- The blocks partition precisely the nonroot labels. -/
theorem unique_parent (c : Nat) (hc : 2 ≤ c) :
    ∃ p, Child p c ∧ ∀ p', Child p' c → p'=p := by
  refine ⟨parent c,has_parent c hc,?_⟩
  intro p hp
  exact (parent_of_child p c hp).symm

theorem roots_have_no_parent (p c : Nat) (hc : c<2) : ¬Child p c := by
  intro h
  have hb := child_ge_twice_parent p c h
  have hc0 : c=0 ∨ c=1 := by omega
  rcases hc0 with rfl | rfl
  · omega
  · have hp : p=0 := by omega
    subst p
    change 2 ≤ 1 ∧ _ at h
    omega

/-- Follow the selected forest child, independently of a fuel budget. -/
def iterate : Nat → Nat → Nat
  | 0,m => m
  | j+1,m => next (iterate j m)

theorem iterate_decode (j m : Nat) : halfRun j (decode m)=decode (iterate j m) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [halfRun,iterate,ih,decode_step]

/-- The universal half-counter orbit is the forest path from root one. -/
theorem universal_decode (j : Nat) : halfRun j 4=decode (iterate j 1) :=
  iterate_decode j 1

/-- Number of off-path children accumulated along the path from root one. -/
def offPathSum : Nat → Nat
  | 0 => 0
  | j+1 => offPathSum j+(arity (iterate j 1)-1)

theorem offPath_eq_phaseWeight (j : Nat) : offPathSum j=phaseWeight j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [offPathSum,phaseWeight,ih,universal_decode,cost_arity]

/-- An auxiliary endpoint of the reset form has twice its compressed label
as the new fuel. The endpoint condition also forces the label to be even. -/
theorem reset_fuel (m A : Nat) (h : decode m=2*A+3) : A=2*m := by
  unfold decode at h
  omega

/-- The actual immediate reset transition, with its fuel expressed as a
forest label. The endpoint is auxiliary; the next active half counter is four. -/
theorem immediate_reset_label (a m : Nat)
    (h : (a=0 ∧ m%3=0) ∨ (a=1 ∧ m%3=1)) :
    step (some (a,2*decode m))=some (2*next m,8) := by
  have hd : (a=0 ∧ decode m%3=0) ∨ (a=1 ∧ decode m%3=1) := by
    simpa only [decode_mod_three] using h
  obtain ⟨A,hs,hA⟩ := direct_reset a (decode m) hd
  rw [decode_step] at hA
  have he := reset_fuel (next m) A hA.symm
  simpa only [he] using hs

/-- The first actual zero update produces the normalized seed immediately
before the selected main child. The nonzero residue is essential. -/
theorem zero_entry_seed (m : Nat) (hm : m%3≠0) :
    (2*decode m)/3+1=next m-1 := by
  unfold decode next nextOffset
  repeat (first | split | omega)

/-- This includes the first actual zero update; its output already has the
normalized form `8*y-3` with `y=next m-1`. -/
theorem zero_entry_label (m : Nat) (hm : m%3≠0) :
    step (some (0,2*decode m))=some (0,8*(next m-1)-3) := by
  have hd := decode_mod_three m
  have hb : (2*decode m)%3≠0 := by omega
  have hs := zero_entry_seed m hm
  have he : 8*((2*decode m)/3)+5=8*(next m-1)-3 := by omega
  simp [step,hb,he]

/-- The auxiliary label `ceil(8*y/3)-1`. It is the next normalized seed
away from an exit; at an exit its double is the new checkpoint fuel. -/
def zeroNext (y : Nat) : Nat := (8*y+2)/3-1

theorem zero_next_guard (y : Nat) (hr : y%3≠0) :
    normalizedZeroStep y=zeroNext y := by
  have h : y%3=1 ∨ y%3=2 := by omega
  rcases h with h | h <;> unfold normalizedZeroStep zeroNext <;> omega

/-- A guarded normalized update is an actual zero-phase transition. -/
theorem zero_update_label (y : Nat) (hy : 1 ≤ y) (hr : y%3≠0) :
    step (some (0,8*y-3))=some (0,8*zeroNext y-3) := by
  have hb : (8*y-3)%3≠0 := by omega
  have he := normalized_zero_step y hy
  rw [zero_next_guard y hr] at he
  unfold zeroStep at he
  simp [step,hb,he]

/-- At an exit the auxiliary label is not another zero seed: the actual
transition resets to half counter four and gives twice that label as fuel. -/
theorem zero_exit_label (y : Nat) (hy : 1 ≤ y) (hr : y%3=0) :
    step (some (0,8*y-3))=some (2*zeroNext y,8) := by
  have hb : (8*y-3)%3=0 := by omega
  have he : 2*((8*y-3)/3)=2*zeroNext y := by
    unfold zeroNext
    omega
  simp [step,hb,he]

#print axioms decode_step
#print axioms cost_arity
#print axioms selected_child
#print axioms child_gt_parent
#print axioms unique_parent
#print axioms roots_have_no_parent
#print axioms universal_decode
#print axioms offPath_eq_phaseWeight
#print axioms reset_fuel
#print axioms immediate_reset_label
#print axioms zero_entry_seed
#print axioms zero_entry_label
#print axioms zero_next_guard
#print axioms zero_update_label
#print axioms zero_exit_label

end Autoproofs.LucysMoonlight.WeightedForest
