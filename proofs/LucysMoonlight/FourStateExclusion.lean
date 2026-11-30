import proofs.LucysMoonlight.TernaryPumping
import proofs.LucysMoonlight.NumericalExclusions

/-!
# No main-phase certificate with at most four paired-ternary DFA states

This optional module joins the pumping theorem to the separately checked
numerical exclusions. It rules out this particular certificate class at the
large blank-reachable checkpoint. It does not decide the machine's behavior
or rule out larger automata or other forms of proof.

The numerical dependency is intentionally outside the default root imports.
-/
namespace Autoproofs.LucysMoonlight.FourStateExclusion

open PairedTernary

/-- Every padding-invariant paired ternary DFA with at most four states whose
numeric language is a main-phase certificate rejects the large checkpoint. -/
theorem checkpoint_excluded {n : Nat} (hn : n ≤ 4)
    (delta : Fin n → Digit → Fin n) (accept : Fin n → Prop) (q0 : Fin n)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q)
    (hI : MainPhaseCertificate (Numeric delta accept q0)) :
    ¬ Numeric delta accept q0 checkpointCounter 8 :=
  four_state_checkpoint_excluded hn delta accept q0 padding
    (NumericalExclusions.excludes_all hI)

/-- Existential form: no such automaton supplies a main-phase certificate
containing the large checkpoint. All encoding assumptions remain explicit. -/
theorem no_certificate {n : Nat} (hn : n ≤ 4) :
    ¬ ∃ (delta : Fin n → Digit → Fin n) (accept : Fin n → Prop) (q0 : Fin n),
      (∀ q, accept (delta q zeroDigit) ↔ accept q) ∧
      MainPhaseCertificate (Numeric delta accept q0) ∧
      Numeric delta accept q0 checkpointCounter 8 := by
  rintro ⟨delta,accept,q0,padding,hI,hi⟩
  exact checkpoint_excluded hn delta accept q0 padding hI hi

#print axioms checkpoint_excluded
#print axioms no_certificate
end Autoproofs.LucysMoonlight.FourStateExclusion
