import proofs.Antihydra.MahlerMarginalTables

namespace Antihydra.MahlerMarginalSeed

open Finset MahlerMarginalTables

private def charge (k n : ℕ) : ℤ := ∑ i ∈ range n, price k (height i 8)

/-- Check the running bill at each endpoint beyond the given starting round. -/
private def scan (k lo : ℕ) (margin : ℤ) : ℕ → ℕ → ℕ → ℤ → Bool
  | 0,_,_,_ => true
  | left+1,n,h,total =>
    let bill := total+price k h
    decide (n+1<lo ∨ bill+margin≤5390*((n:ℤ)+1)-22520) &&
      scan k lo margin left (n+1) (3*h/2) bill

private theorem valid {k lo : ℕ} {margin : ℤ} (n left : ℕ)
    (ok : scan k lo margin left n (height n 8) (charge k n)=true) :
    ∀ t, n<t → t≤n+left → lo≤t → charge k t+margin≤5390*(t:ℤ)-22520 := by
  induction left generalizing n with
  | zero => omega
  | succ l ih =>
    have step : charge k (n+1)=charge k n+price k (height n 8) := sum_range_succ _ n
    have parts := Bool.and_eq_true_iff.mp ok
    have now := of_decide_eq_true parts.1
    rw [←step] at now
    intro t low high eligible
    by_cases next : t=n+1
    · subst t
      push_cast
      exact now.resolve_left (by omega)
    · have tail : scan k lo margin l (n+1) (height (n+1) 8) (charge k (n+1))=true := by
        rw [step]
        exact parts.2
      exact ih (n+1) tail t (by omega) (by omega) eligible

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seven_eval : scan 7 71 1032 128 0 8 0=true := by decide +kernel

/-- The seven-bit residue-price test passes at every genuine seed prefix from
    71 through 128, including the uniform correction of 1,032 units. -/
theorem seven_bit {n : ℕ} (lo : 71≤n) (hi : n≤128) :
    (∑ i ∈ range n, price 7 (height i 8))+1032≤5390*(n:ℤ)-22520 := by
  have ok : scan 7 71 1032 128 0 (height 0 8) (charge 7 0)=true := by
    simpa [charge,height] using seven_eval
  exact valid 0 128 ok n (by omega) hi lo

/-- At round seventy the same sufficient test still fails. -/
theorem at_seventy : (∑ i ∈ range 70, price 7 (height i 8))=355818 := by decide +kernel

#print axioms seven_bit
#print axioms at_seventy

end Antihydra.MahlerMarginalSeed
