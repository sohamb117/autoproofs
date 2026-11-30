import proofs.Antihydra.QuantitativeWindows
import proofs.Antihydra.SeedMillion

namespace Antihydra.SeedMargin
open PrefixCertificate
open private fast fast_eq from proofs.Antihydra.SeedMillion
open private valid_evaluate add_steps from proofs.Antihydra.PrefixCertificate
open private evens_mono from proofs.Antihydra.QuantitativeWindows

/-- A certified checkpoint for the proportion 21/46. -/
private def Margin (n : ℕ) : Prop := ∀ t ≤ n, 21*t ≤ 46*evens t
private def Reached (n x : ℕ) (c : ℤ) : Prop :=
  height n 8 = x ∧ credit n 8 = c ∧ Margin n

private theorem initial : Reached 0 8 0 := by
  refine ⟨rfl,rfl,?_⟩
  intro t ht
  simp [Nat.le_zero.mp ht]

/-- Between two checkpoints, counting only the evens already seen gives
    a uniform lower bound. A one-round interval can also use its right endpoint. -/
private theorem bridge {n m : ℕ} {c d : ℤ}
    (prev : Margin n) (hc : credit n 8 = c) (hd : credit (n+m) 8 = d)
    (test : 63*((n:ℤ)+m) ≤ 46*(n+c) ∨ (m=1 ∧ 17*((n:ℤ)+m) ≤ 46*d)) :
    Margin (n+m) := by
  intro t ht
  by_cases earlier : t ≤ n
  · exact prev t earlier
  rcases test with left | ⟨one,right⟩
  · have h := evens_mono (by omega : n ≤ t)
    rw [credit_eq_evens] at hc
    omega
  · have h : t = n+m := by omega
    subst t
    rw [credit_eq_evens] at hd
    omega

/-- Independently check the new height and credit delta for a block. -/
private theorem advance (e : ℕ) {n x y : ℕ} {c d : ℤ} (prev : Reached n x c)
    (check : (evaluate e x).last = y ∧ (evaluate e x).change = d)
    (test : 63*((n:ℤ)+(2^e:ℕ)) ≤ 46*(n+c) ∨
      ((2^e:ℕ)=1 ∧ 17*((n:ℤ)+(2^e:ℕ)) ≤ 46*(c+d))) :
    Reached (n+2^e) y (c+d) := by
  obtain ⟨hx,hc,prev⟩ := prev
  have h := valid_evaluate e x
  obtain ⟨hy,hd⟩ := add_steps n (2^e) 8
  rw [hx,h.1,check.1] at hy
  rw [hx,hc,h.2.1,check.2] at hd
  exact ⟨hy,hd,bridge prev hc hd test⟩


private def fastEval (e x : ℕ) : Block :=
  if e < 3 then evaluate e x else fast (e-3) x

private theorem fastEval_spec (e x : ℕ) : fastEval e x = evaluate e x := by
  by_cases small : e < 3
  · simp [fastEval,small]
  · simp [fastEval,small,fast_eq,show e-3+3=e by omega]

private theorem advance_fast (e : ℕ) {n x y : ℕ} {c d : ℤ} (prev : Reached n x c)
    (check : (fastEval e x).last = y ∧ (fastEval e x).change = d)
    (test : 63*((n:ℤ)+(2^e:ℕ)) ≤ 46*(n+c) ∨
      ((2^e:ℕ)=1 ∧ 17*((n:ℤ)+(2^e:ℕ)) ≤ 46*(c+d))) :
    Reached (n+2^e) y (c+d) :=
  advance e prev (by simpa only [fastEval_spec] using check) test

open Lean Elab Command
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1048576

/-- Choose dyadic lengths small enough that the last known count of evens
    pays for the entire block. Independently check each proposed endpoint
    and the comparison that justifies this choice. -/
elab "certify_margin_prefix" limit:num : command => do
  let intTerm (z : Int) : CommandElabM (TSyntax `term) :=
    if z < 0 then `(-$(quote z.natAbs)) else return quote z.natAbs
  let mut n := 0
  let mut x := 8
  let mut c : Int := 0
  let mut prev := mkIdent `initial
  while n < limit.getNat do
    let evens := ((c+n)/3).toNat
    let room := max 1 (46*evens/21 - n)
    let e := Nat.log2 (min (limit.getNat-n) room)
    let size := 2^e
    let b := fastEval e x
    let name := mkIdent <| Name.mkSimple ("margin" ++ toString (n+size))
    let newN := quote (n+size)
    -- Keep the large terminal height as a kernel numeral throughout.
    let yName := mkPrivateName (← getEnv)
      ((← getCurrNamespace) ++ Name.mkSimple ("marginEndpoint" ++ toString (n+size)))
    liftCoreM <| addDecl <| .defnDecl {
      name := yName
      levelParams := []
      type := mkConst ``Nat
      value := mkRawNatLit b.last
      hints := .abbrev
      safety := .safe
    }
    let y := mkIdent yName
    let credit ← intTerm (c+b.change)
    let delta ← intTerm b.change
    elabCommand (← `(private theorem $name : Reached $newN $y $credit :=
      advance_fast $(quote e) (n := $(quote n)) (d := $delta) $prev (by decide +kernel) (by decide +kernel)))
    n := n+size
    x := b.last
    c := c+b.change
    prev := name

certify_margin_prefix 90112

/-- The exact minimum of E(t)/t on the first 90,112 positive prefixes is
    attained at t = 46. -/
theorem early_lower {t : ℕ} (ht : t ≤ 90112) : 21*t ≤ 46*evens t :=
  margin90112.2.2 t ht

theorem sharp_at_46 : evens 46 = 21 := by decide +kernel

/-- A verified count at one checkpoint pays for all later prefixes up to m
    whenever 21*m is no larger than 46 times the count already seen. -/
private theorem extend {n m : ℕ} {c : ℤ}
    (earlier : ∀ t ≤ n, 21*t ≤ 46*evens t) (hc : credit n 8 = c)
    (enough : 63*(m:ℤ) ≤ 46*(n+c)) : ∀ t ≤ m, 21*t ≤ 46*evens t := by
  intro t ht
  by_cases h : t ≤ n
  · exact earlier t h
  · have H := evens_mono (by omega : n ≤ t)
    rw [credit_eq_evens] at hc
    omega

/-- Reuse the exact 8192-round checkpoint counts already checked in
    SeedMillion. Every comparison below is an integer calculation. -/
elab "extend_margin_by_checkpoints" : command => do
  let blockName (j : Nat) := mkIdent <| Name.mkSimple ("block" ++ toString j)
  let marginName (j : Nat) := mkIdent <| Name.mkSimple ("through" ++ toString j)
  let ids := (Array.range 118).map (fun j => blockName (j+11))
  let modId := mkIdent `proofs.Antihydra.SeedMillion
  elabCommand (← `(open private $ids* from $modId))
  for j in [11:129] do
    let start := quote (8192*j)
    let stop := quote (if j < 128 then 8192*(j+1) else 1147196)
    let prev : TSyntax `term ← if j=11 then `(fun _ h => SeedMargin.early_lower h)
      else pure (marginName (j-1))
    let block := blockName j
    let name := marginName j
    elabCommand (← `(private theorem $name : ∀ t ≤ $stop, 21*t ≤ 46*evens t :=
      extend (n := $start) $prev ($block).2.1 (by decide +kernel)))

extend_margin_by_checkpoints

/-- On every positive prefix through 1,147,196, at least 21/46 of the
    heights are even. Equality at t=46 proves this proportion is sharp. -/
theorem finite_minimum : (∀ t ≤ 1147196, 21*t ≤ 46*evens t) ∧ evens 46 = 21 :=
  ⟨through128, SeedMargin.sharp_at_46⟩

#print axioms finite_minimum

end Antihydra.SeedMargin
