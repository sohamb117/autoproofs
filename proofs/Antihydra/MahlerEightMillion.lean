import proofs.Antihydra.MahlerFourMillion

namespace Antihydra.MahlerOrbit.EightMillion

open Lean Elab Command
open private fast Reached advance from proofs.Antihydra.SeedMillion
open private endpoint512 block512 from proofs.Antihydra.MahlerFourMillion

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 8388608

/-- Continue the published block-512 endpoint. Each proposed numerical summary
    is independently checked by the kernel. -/
elab "certify_eight_million" : command => do
  let intTerm (z : Int) : CommandElabM (TSyntax `term) :=
    if z < 0 then `(-$(quote z.natAbs)) else return quote z.natAbs
  let .defnInfo first ← getConstInfo ``endpoint512 | throwError "missing endpoint definition"
  let .lit (.natVal start) := first.value | throwError "expected a numerical endpoint"
  let mut x := start
  let mut c : Int := 2093612
  let mut prev := mkIdent `block512
  for i in [512:1024] do
    let b := fast 10 x
    let name := mkIdent <| Name.mkSimple ("block" ++ toString (i+1))
    let yName := mkPrivateName (← getEnv)
      ((← getCurrNamespace) ++ Name.mkSimple ("endpoint" ++ toString (i+1)))
    liftCoreM <| addDecl <| .defnDecl {
      name := yName, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit b.last,
      hints := .abbrev, safety := .safe }
    let y := mkIdent yName
    let credit ← intTerm (c+b.change)
    let delta ← intTerm b.change
    elabCommand (← `(private theorem $name : Reached $(quote ((i+1)*8192)) $y $credit :=
      advance 10 (n := $(quote (i*8192))) (d := $delta) $prev (by decide +kernel)))
    if (i+1)%32 = 0 then IO.eprintln s!"Checked block {i+1} of 1024"
    prev := name
    x := b.last
    c := c+b.change

certify_eight_million

theorem summary : ¬haltedBy 8388608 8 ∧ credit 8388608 8 = 4186885 :=
  ⟨block1024.2.2,block1024.2.1⟩

theorem even_count : evens 8388608 = 4191831 := by
  have h := summary.2
  rw [credit_eq_evens] at h
  omega

theorem prefix_bound {N : ℕ} (hN : N ≤ 12575493) : N ≤ 3*evens N := by
  by_cases early : N ≤ 8388608
  · have hn : 0 ≤ credit N 8 := le_of_not_gt (fun h => summary.1 ⟨N,early,h⟩)
    rw [credit_eq_evens] at hn
    omega
  · have mono : Monotone evens := by
      apply monotone_nat_of_le_succ
      intro n
      rw [evens]
      omega
    have count := mono (show 8388608 ≤ N by omega)
    rw [even_count] at count
    omega

#print axioms prefix_bound

end Antihydra.MahlerOrbit.EightMillion
