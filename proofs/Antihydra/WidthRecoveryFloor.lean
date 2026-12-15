import proofs.Antihydra.SeedMillion

namespace Antihydra.WidthRecoveryFloor

open SeedMillion PrefixCertificate
open private endpoint128 block128 fast fast_eq from proofs.Antihydra.SeedMillion
open private add_steps valid_evaluate from proofs.Antihydra.PrefixCertificate

private def Snapshot (o x : ℕ) (g : ℤ) : Prop :=
  height (1048576+o) 8=x ∧ credit (1048576+o) 8=522584+g ∧
  ∀ i, 44≤i → i≤o → 522584<credit (1048576+i) 8

private theorem start {x : ℕ}
    (checked : height 44 endpoint128=x ∧ credit 44 endpoint128=1) : Snapshot 44 x 1 := by
  have pair := add_steps 1048576 44 8
  rw [block128.1,SeedMillion.summary.2,checked.1,checked.2] at pair
  refine ⟨pair.1,pair.2,?_⟩
  intro i lo hi
  have : i=44 := by omega
  rw [this,pair.2]
  decide

private theorem advance (k : ℕ) {o x y : ℕ} {g d : ℤ} (old : Snapshot o x g)
    (checked : (fast k x).last=y ∧ (fast k x).change=d ∧ 0<g+(fast k x).floor) :
    Snapshot (o+2^(k+3)) y (g+d) := by
  rw [fast_eq k] at checked
  obtain ⟨hl,hd,hf⟩ := checked
  obtain ⟨endHeight,endCredit,previousFloor⟩ := old
  obtain ⟨eh,ec,ef⟩ := valid_evaluate (k+3) x
  obtain ⟨h,c⟩ := add_steps (1048576+o) (2^(k+3)) 8
  rw [endHeight,eh,hl,Nat.add_assoc] at h
  rw [endHeight,endCredit,ec,hd,Nat.add_assoc] at c
  refine ⟨h,by omega,?_⟩
  intro i after before
  by_cases earlier : i≤o
  · exact previousFloor _ after earlier
  have ix : 1048576+o+(i-o)=1048576+i := by omega
  have cut := (add_steps (1048576+o) (i-o) 8).2
  rw [ix,endHeight,endCredit] at cut
  have bound := ef (i-o) (by omega)
  omega

open Lean Elab Command

private def numeral (name : String) (v : ℕ) : CommandElabM (TSyntax `ident) := do
  let id := mkPrivateName (←getEnv) ((←getCurrNamespace) ++ Name.mkSimple name)
  liftCoreM <| addDecl <| .defnDecl {
    name := id, levelParams := [], type := mkConst ``Nat,
    value := mkRawNatLit v, hints := .abbrev, safety := .safe }
  pure (mkIdent id)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1048576

/-- Store candidate endpoints as binary numerals; the proof of each new block
    checks its endpoint, credit change and all-prefix lower bound in the kernel. -/
elab "certify_width_floors" : command => do
  let env ← getEnv
  let some (.defnInfo info) := env.find? ``endpoint128
    | throwError "Checkpoint height unavailable"
  let .lit (.natVal initial) := info.value
    | throwError "Checkpoint height is not a binary numeral"
  let intTerm (z : Int) : CommandElabM (TSyntax `term) :=
    if z < 0 then `(-$(quote z.natAbs)) else pure (quote z.natAbs)
  let mut x := initial
  for _ in [:44] do x := 3*x/2
  let h ← numeral "initialHeight" x
  let mut previous := mkIdent `floorAt44
  elabCommand (← `(private theorem $previous : Snapshot 44 $h 1 :=
    start (by decide +kernel)))
  let mut o := 44
  let mut g : Int := 1
  for j in [:11] do
    let b := fast 12 x
    let name := mkIdent <| Name.mkSimple ("floorBlock" ++ toString (j+1))
    let newHeight ← numeral ("heightBlock" ++ toString (j+1)) b.last
    let endOffset := quote (o+32768)
    let endGain ← intTerm (g+b.change)
    let delta ← intTerm b.change
    elabCommand (← `(private theorem $name : Snapshot $endOffset $newHeight $endGain :=
      advance 12 (d:=$delta) $previous (by decide +kernel)))
    IO.eprintln s!"Checked width floor through offset {o+32768}, relative credit {g+b.change}"
    previous := name
    o := o+32768
    x := b.last
    g := g+b.change

certify_width_floors

/-- The first 44 offsets contain all eligible visits. The minimum thereafter
    is exactly 522586, attained at offset 44. -/
theorem postvisit_minimum :
    credit (1048576+44) 8+1=522586 ∧
    ∀ i : ℕ, 44≤i → i≤524288 → 522586≤credit (1048576+i) 8+1 := by
  constructor
  · rw [floorAt44.2.1]
    decide
  intro i lower upper
  by_cases certified : i≤360492
  · have h := floorBlock11.2.2 i lower certified
    omega
  have paid : 686381≤credit (1048576+360492) 8 := by rw [floorBlock11.2.1];decide
  have fall := credit_lower (1048576+360492) (i-360492) 8
  rw [show 1048576+360492+(i-360492)=1048576+i by omega] at fall
  omega

#print axioms postvisit_minimum

end Antihydra.WidthRecoveryFloor
