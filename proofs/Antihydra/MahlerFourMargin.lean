import proofs.Antihydra.MahlerFourMillion
import proofs.Antihydra.SeedMargin

namespace Antihydra.MahlerOrbit.FourMillion

open Lean Elab Command
open private extend from proofs.Antihydra.SeedMargin

/-- Reuse the kernel-certified block endpoints. Each old count already
    pays the 21/46 requirement at the end of the following block. -/
elab "certify_four_million_margin" : command => do
  let block (j : Nat) := mkIdent <| Name.mkSimple ("block" ++ toString j)
  let through (j : Nat) := mkIdent <| Name.mkSimple ("boundThrough" ++ toString j)
  let ids := (Array.range 385).map (fun j => block (j+128))
  let modId := mkIdent `proofs.Antihydra.MahlerFourMillion
  elabCommand (← `(open private $ids* from $modId))
  for j in [128:513] do
    let start := quote (8192*j)
    let stop := quote (if j < 512 then 8192*(j+1) else 4591176)
    let prev : TSyntax `term ← if j=128 then
      `(fun t ht => SeedMargin.finite_minimum.1 t (by omega))
      else pure (through (j-1))
    let b := block j
    let name := through j
    elabCommand (← `(private theorem $name : ∀ t ≤ $stop, 21*t ≤ 46*evens t :=
      extend (n := $start) $prev ($b).2.1 (by decide +kernel)))

certify_four_million_margin

/-- The exact minimum over this entire extended range is attained at 46. -/
theorem sharp_margin : (∀ t ≤ 4591176, 21*t ≤ 46*evens t) ∧ evens 46 = 21 :=
  ⟨boundThrough512,SeedMargin.sharp_at_46⟩

#print axioms sharp_margin

end Antihydra.MahlerOrbit.FourMillion
