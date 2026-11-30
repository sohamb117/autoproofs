import proofs.LucysMoonlight.ResetInverse
import proofs.LucysMoonlight.MainPhaseCertificate

/-!
# Shared computation of the universal main orbit and its cost

The iterator permits bounded, independently checked segments to be composed.
The final rejection lemma concerns membership in a main-phase certificate;
it makes no global halting or nonhalting claim about a rejected checkpoint.
-/
namespace Autoproofs.LucysMoonlight.JointOrbit

def advance (p : Nat × Nat) : Nat × Nat :=
  (halfStep p.1, p.2 + mainCost (2*p.1))

/-- A shared tail-recursive computation of half-counter and cumulative cost. -/
def iterate : Nat → (Nat × Nat) → Nat × Nat
  | 0, p => p
  | k+1, p => iterate k (advance p)

theorem iterate_succ (k : Nat) (p : Nat × Nat) :
    iterate (k+1) p = advance (iterate k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (advance p)

theorem iterate_add (m n : Nat) (p : Nat × Nat) :
    iterate (m+n) p = iterate n (iterate m p) := by
  induction m generalizing p with
  | zero => simp only [Nat.zero_add,iterate]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (advance p)

theorem iterate_base (k : Nat) : iterate k (4,0) = (halfRun k 4,phaseWeight k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ,ih]; rfl

theorem checkpoint_values (k n w : Nat) (h : iterate k (4,0) = (n,w)) :
    halfRun k 4 = n ∧ phaseWeight k = w := by
  have hs := iterate_base k
  rw [h] at hs
  exact ⟨(congrArg Prod.fst hs).symm,(congrArg Prod.snd hs).symm⟩

/-- A certificate propagates along every funded universal main prefix. -/
theorem certificate_prefix {I : Nat → Nat → Prop} (hI : MainPhaseCertificate I)
    (k a : Nat) (hw : phaseWeight k ≤ a) (hi : I a 8) :
    I (a-phaseWeight k) (2*halfRun k 4) := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    have hprev : phaseWeight k ≤ a := by simp only [phaseWeight] at hw; omega
    have hfund : mainCost (2*halfRun k 4) ≤ a-phaseWeight k := by
      simp only [phaseWeight] at hw
      omega
    have hnext := hI.closed _ _ hfund (ih hprev)
    have ha : a-phaseWeight k-mainCost (2*halfRun k 4) = a-phaseWeight (k+1) := by
      simp only [phaseWeight]
      omega
    simpa only [ha,main_even,halfRun] using hnext

/-- A checked checkpoint at either forbidden main boundary rules out initial
membership in every main-phase certificate. This does not claim nonhalting. -/
theorem rejects_of_checkpoint {I : Nat → Nat → Prop} (hI : MainPhaseCertificate I)
    (k n w a : Nat) (h : iterate k (4,0) = (n,w))
    (hw : w ≤ a) (hbad : a = w ∨ (a = w+1 ∧ n%3=1)) : ¬ I a 8 := by
  intro hi
  obtain ⟨hn,hweight⟩ := checkpoint_values k n w h
  have hp := certificate_prefix hI k a (by rw [hweight]; exact hw) hi
  rw [hn,hweight] at hp
  rcases hbad with rfl | ⟨rfl,hr⟩
  · simp only [Nat.sub_self] at hp
    exact hI.excludes_zero (2*n) hp
  · have heq : w+1-w = 1 := by omega
    rw [heq] at hp
    exact hI.excludes_reset (2*n) (by omega) hp

end Autoproofs.LucysMoonlight.JointOrbit
