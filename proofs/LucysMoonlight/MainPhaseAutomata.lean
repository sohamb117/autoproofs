import Lean.Elab.Tactic.Omega

/-!
Core-only lemmas for least-significant-first ternary carry automata.
The natural-counter encoding, concrete table instantiations, and full native
checker soundness are separate obligations; these are generic word-level results.
No certificate or conclusion about the large Moonlight checkpoint is asserted.
-/
namespace Autoproofs.LucysMoonlight.MainPhaseAutomata

/-- Signed positional evaluation; each entry may already be a linear combination
of several ordinary ternary digits. -/
def weightedValue : List Int → Int
  | [] => 0
  | d :: ds => d + 3 * weightedValue ds

/-- Every transition is exact: `3 * next = carry + digitSum`. This includes
the native checker's divisibility guard, rather than merely rounded division. -/
def CarryRun : Int → List Int → Int → Prop
  | c, [], z => c = z
  | c, d :: ds, z => ∃ next, 3 * next = c + d ∧ CarryRun next ds z

/-- Telescoping carries characterize the entire exact run, in both directions. -/
theorem carry_run_iff (c z : Int) (ds : List Int) :
    CarryRun c ds z ↔ (3 : Int) ^ ds.length * z = c + weightedValue ds := by
  induction ds generalizing c with
  | nil => simp [CarryRun, weightedValue, eq_comm]
  | cons d ds ih =>
    simp only [CarryRun, List.length_cons, weightedValue]
    constructor
    · rintro ⟨next, hstep, hrest⟩
      have hv := (ih next).mp hrest
      calc
        (3 : Int) ^ (ds.length + 1) * z = 3 * ((3 : Int) ^ ds.length * z) := by
          simp only [Int.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = c + (d + 3 * weightedValue ds) := by rw [hv]; omega
    · intro h
      refine ⟨(3 : Int) ^ ds.length * z - weightedValue ds, ?_, ?_⟩
      · have hp : (3 : Int) ^ (ds.length + 1) * z =
            3 * ((3 : Int) ^ ds.length * z) := by
          simp only [Int.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        rw [hp] at h
        rw [Int.mul_sub]
        omega
      · apply (ih _).mpr
        omega

/-- Starting at minus the constant and ending at zero checks exact equality. -/
theorem carry_zero_iff (constant : Int) (ds : List Int) :
    CarryRun (-constant) ds 0 ↔ weightedValue ds = constant := by
  rw [carry_run_iff]
  simp only [Int.mul_zero]
  constructor
  · intro h
    apply Int.eq_of_sub_eq_zero
    simpa only [Int.sub_eq_add_neg, Int.add_comm] using h.symm
  · intro h
    rw [h]
    exact (Int.add_left_neg constant).symm

/-- The equation used above is exactly the native guarded division update. -/
theorem carry_step_iff (c d next : Int) :
    3 * next = c + d ↔ (c + d) % 3 = 0 ∧ next = (c + d) / 3 := by
  constructor
  · intro h
    rw [← h]
    constructor
    · exact Int.mul_emod_right 3 next
    · exact (Int.mul_ediv_cancel_left next (by decide : (3 : Int) ≠ 0)).symm
  · rintro ⟨hmod, hn⟩
    rw [hn]
    exact Int.mul_ediv_cancel_of_emod_eq_zero hmod

/-- The four coordinates used by the native relations: a, b, a', b'.
Digit bounds are unnecessary for the carry algebra; the DFA alphabet enforces them. -/
structure Four where
  a : Int
  b : Int
  aNext : Int
  bNext : Int
  deriving DecidableEq

def linear (coeff d : Four) : Int :=
  coeff.a * d.a + coeff.b * d.b + coeff.aNext * d.aNext + coeff.bNext * d.bNext

def decodeFour : List Four → Four
  | [] => ⟨0, 0, 0, 0⟩
  | d :: ds =>
    let tail := decodeFour ds
    ⟨d.a + 3 * tail.a, d.b + 3 * tail.b,
     d.aNext + 3 * tail.aNext, d.bNext + 3 * tail.bNext⟩

theorem weighted_linear (coeff : Four) (word : List Four) :
    weightedValue (word.map (linear coeff)) = linear coeff (decodeFour word) := by
  induction word with
  | nil => simp [weightedValue, decodeFour, linear]
  | cons d ds ih =>
    simp only [List.map_cons, weightedValue, ih, decodeFour, linear]
    simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

/-- Exact relation semantics for one equation, without a trust assumption
about machine arithmetic or a foreign executable's quotient operations. -/
theorem linear_carry_iff (coeff : Four) (constant : Int) (word : List Four) :
    CarryRun (-constant) (word.map (linear coeff)) 0 ↔
      linear coeff (decodeFour word) = constant := by
  rw [carry_zero_iff, weighted_linear]

/-- A relation automaton may be nondeterministic; no finiteness is needed for
the induction. A concrete certificate will instantiate the state types by Fin. -/
def RelRun {R A : Type} (edge : R → A → R → Prop) : R → List A → R → Prop
  | r, [], z => r = z
  | r, d :: ds, z => ∃ next, edge r d next ∧ RelRun edge next ds z

def dfaRun {Q A : Type} (delta : Q → A → Q) : Q → List A → Q
  | q, [] => q
  | q, d :: ds => dfaRun delta (delta q d) ds

/-- Local closure of the finite product table extends to every accepted
relation word. Both DFA runs read the same tuple alphabet, with the appropriate
input/output projection incorporated in their respective transition maps. -/
theorem product_invariant_run {R Q A : Type}
    (edge : R → A → R → Prop) (deltaIn deltaOut : Q → A → Q)
    (P : R → Q → Q → Prop)
    (closed : ∀ r qi qo d next, P r qi qo → edge r d next →
      P next (deltaIn qi d) (deltaOut qo d))
    (word : List A) (r z : R) (qi qo : Q)
    (hP : P r qi qo) (hrun : RelRun edge r word z) :
    P z (dfaRun deltaIn qi word) (dfaRun deltaOut qo word) := by
  induction word generalizing r qi qo with
  | nil =>
    change r = z at hrun
    subst z
    exact hP
  | cons d ds ih =>
    obtain ⟨next, hedge, htail⟩ := hrun
    exact ih next (deltaIn qi d) (deltaOut qo d)
      (closed r qi qo d next hP hedge) htail

/-- A finite product certificate needs only a starting member, local edge
closure, and absence of a bad final triple. Exhaustive native exploration is
not trusted by this theorem: these hypotheses must themselves be checked. -/
theorem product_certificate_sound {R Q A : Type}
    (edge : R → A → R → Prop) (deltaIn deltaOut : Q → A → Q)
    (final : R → Prop) (accept : Q → Prop) (P : R → Q → Q → Prop)
    (r0 : R) (q0 : Q)
    (initial : P r0 q0 q0)
    (closed : ∀ r qi qo d next, P r qi qo → edge r d next →
      P next (deltaIn qi d) (deltaOut qo d))
    (noBadFinal : ∀ r qi qo, P r qi qo → final r → accept qi → accept qo)
    (word : List A) (z : R) (hrun : RelRun edge r0 word z) (hz : final z) :
    accept (dfaRun deltaIn q0 word) → accept (dfaRun deltaOut q0 word) := by
  exact noBadFinal z _ _
    (product_invariant_run edge deltaIn deltaOut P closed word r0 z q0 q0 initial hrun) hz

/-- A table whose edges have the claimed carry equation gives a scalar
exact carry run for every equation index. -/
theorem table_run_exact {R A E : Type}
    (edge : R → A → R → Prop) (value : R → E → Int) (digitSum : E → A → Int)
    (exactEdge : ∀ r d next, edge r d next →
      ∀ e, 3 * value next e = value r e + digitSum e d)
    (word : List A) (r z : R) (hrun : RelRun edge r word z) (e : E) :
    CarryRun (value r e) (word.map (digitSum e)) (value z e) := by
  induction word generalizing r with
  | nil =>
    change r = z at hrun
    subst z
    rfl
  | cons d ds ih =>
    obtain ⟨next, hedge, htail⟩ := hrun
    exact ⟨value next e, exactEdge r d next hedge e, ih next htail⟩

/-- Completeness is essential: every symbol whose carry numerators are all
divisible by three must have a listed successor. For finite alphabet, state, and equation-index
spaces, both `completeEdge` and `exactEdge` are finite checks. -/
theorem table_run_complete {R A E : Type}
    (edge : R → A → R → Prop) (value : R → E → Int) (digitSum : E → A → Int)
    (exactEdge : ∀ r d next, edge r d next →
      ∀ e, 3 * value next e = value r e + digitSum e d)
    (completeEdge : ∀ r d, (∀ e, (value r e + digitSum e d) % 3 = 0) →
      ∃ next, edge r d next)
    (word : List A) (r : R)
    (hrem : ∀ e, value r e + weightedValue (word.map (digitSum e)) = 0) :
    ∃ z, RelRun edge r word z ∧ ∀ e, value z e = 0 := by
  induction word generalizing r with
  | nil =>
    refine ⟨r, rfl, ?_⟩
    intro e
    simpa [weightedValue] using hrem e
  | cons d ds ih =>
    have guards : ∀ e, (value r e + digitSum e d) % 3 = 0 := by
      intro e
      have h := hrem e
      simp only [List.map_cons, weightedValue] at h
      omega
    obtain ⟨next, hedge⟩ := completeEdge r d guards
    have htail : ∀ e, value next e + weightedValue (ds.map (digitSum e)) = 0 := by
      intro e
      have h := hrem e
      have he := exactEdge r d next hedge e
      simp only [List.map_cons, weightedValue] at h
      omega
    obtain ⟨z, hz, hzero⟩ := ih next htail
    exact ⟨z, ⟨next, hedge, hz⟩, hzero⟩

/-- The accepted relation words are exactly the conjunction of their linear
weighted equations, provided table edges are both sound and complete. -/
theorem table_accepts_iff {R A E : Type}
    (edge : R → A → R → Prop) (value : R → E → Int) (digitSum : E → A → Int)
    (constant : E → Int) (r0 : R)
    (initial : ∀ e, value r0 e = -constant e)
    (exactEdge : ∀ r d next, edge r d next →
      ∀ e, 3 * value next e = value r e + digitSum e d)
    (completeEdge : ∀ r d, (∀ e, (value r e + digitSum e d) % 3 = 0) →
      ∃ next, edge r d next)
    (word : List A) :
    (∃ z, RelRun edge r0 word z ∧ ∀ e, value z e = 0) ↔
      ∀ e, weightedValue (word.map (digitSum e)) = constant e := by
  constructor
  · rintro ⟨z, hrun, hzero⟩ e
    have hc := table_run_exact edge value digitSum exactEdge word r0 z hrun e
    rw [initial e, hzero e] at hc
    exact (carry_zero_iff (constant e) _).mp hc
  · intro heq
    apply table_run_complete edge value digitSum exactEdge completeEdge word r0
    intro e
    rw [initial e, heq e]
    omega

/-- Combining arithmetic-table completeness with the finite product invariant
converts local checked tables into closure for every numeric relation word. -/
theorem checked_tables_preserve {R Q A E : Type}
    (edge : R → A → R → Prop) (value : R → E → Int) (digitSum : E → A → Int)
    (constant : E → Int) (r0 : R)
    (initialCarry : ∀ e, value r0 e = -constant e)
    (exactEdge : ∀ r d next, edge r d next →
      ∀ e, 3 * value next e = value r e + digitSum e d)
    (completeEdge : ∀ r d, (∀ e, (value r e + digitSum e d) % 3 = 0) →
      ∃ next, edge r d next)
    (deltaIn deltaOut : Q → A → Q) (accept : Q → Prop) (P : R → Q → Q → Prop)
    (q0 : Q) (initialProduct : P r0 q0 q0)
    (closed : ∀ r qi qo d next, P r qi qo → edge r d next →
      P next (deltaIn qi d) (deltaOut qo d))
    (noBadFinal : ∀ r qi qo, P r qi qo → (∀ e, value r e = 0) → accept qi → accept qo)
    (word : List A) (heq : ∀ e, weightedValue (word.map (digitSum e)) = constant e) :
    accept (dfaRun deltaIn q0 word) → accept (dfaRun deltaOut q0 word) := by
  obtain ⟨z, hrun, hzero⟩ :=
    (table_accepts_iff edge value digitSum constant r0 initialCarry exactEdge completeEdge word).mpr heq
  exact product_certificate_sound edge deltaIn deltaOut (fun r => ∀ e, value r e = 0)
    accept P r0 q0 initialProduct closed noBadFinal word z hrun hzero

end Autoproofs.LucysMoonlight.MainPhaseAutomata
