import proofs.Antihydra.CheckpointFrontier

namespace Antihydra.CheckpointSeed

open PrefixCertificate
open private valid_evaluate add_steps from proofs.Antihydra.PrefixCertificate
open private fast fast_eq from proofs.Antihydra.SeedMillion

/-- Five fixed dyadic rays containing the frontier mesh as a subset. -/
def grid (u : ℕ) : Prop :=
  ∃ k : ℕ, u=2^k ∨ u=3*2^k ∨ u=5*2^k ∨ u=7*2^k ∨ u=25*2^k

private def reached (n x : ℕ) (c : ℤ) := height n 8=x ∧ credit n 8=c

private theorem initial : reached 0 8 0 := ⟨rfl,rfl⟩

private def evaluateFast (e x : ℕ) : Block :=
  if e<3 then evaluate e x else fast (e-3) x

private theorem fast_spec (e x : ℕ) : evaluateFast e x=evaluate e x := by
  by_cases small : e<3
  · simp [evaluateFast,small]
  · simp [evaluateFast,small,fast_eq,show e-3+3=e by omega]

private theorem advance (e : ℕ) {n x y : ℕ} {c d : ℤ} (prev : reached n x c)
    (next : (evaluateFast e x).last=y ∧ (evaluateFast e x).change=d) :
    reached (n+2^e) y (c+d) := by
  rw [fast_spec] at next
  obtain ⟨hpos,hcredit⟩ := prev
  obtain ⟨hend,hchange,_⟩ := valid_evaluate e x
  obtain ⟨h₁,h₂⟩ := add_steps n (2^e) 8
  rw [hpos,hend,next.1] at h₁
  rw [hpos,hcredit,hchange,next.2] at h₂
  exact ⟨h₁,h₂⟩

private theorem next_credit {n x : ℕ} {c : ℤ} (e : ℕ)
    (hx : height n 8=x) (hc : credit n 8=c) :
    credit (n+2^e) 8 = c+(evaluateFast e x).change := by
  rw [(add_steps n (2^e) 8).2,hx,hc,fast_spec,(valid_evaluate e x).2.1]

private def sampleBounds (u : ℕ) : Prop :=
  23*u≤48*evens u ∧ (u%3≠0 → u%7≠0 → 63*u≤128*evens u)

private theorem from_credit {u : ℕ} {c : ℤ} (bank : credit u 8=c)
    (test : 7*u≤16*c ∧ (u%3≠0 → u%7≠0 → 61*u≤128*c)) : sampleBounds u := by
  rw [credit_eq_evens] at bank
  refine ⟨by have := test.1; omega,?_⟩
  intro three seven
  have := test.2 three seven
  omega

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1048576

/-- Check small sample endpoints in increasing order, then reuse the exact
8192-step credit certificates already present in the million-round proof. -/
elab "certify_grid_counts" : command => do
  let name (s : String) (i : Nat) := mkIdent (Name.mkSimple (s ++ toString i))
  let mut points : List Nat := []
  for k in [:21] do
    for m in [1,3,5,7] do
      let u := m*2^k
      if u≤1048576 then points := u::points
  points := points.mergeSort (· < ·)
  let large25 := (List.range 3).map fun j => (25*2^(j+13) : Nat)
  let ids := ((points ++ large25).filterMap (fun u => if u%8192=0 then some (name "block" (u/8192)) else none)).toArray
  let moduleId := mkIdent `proofs.Antihydra.SeedMillion
  elabCommand (← `(open private $ids* from $moduleId))
  let mut prev := mkIdent `initial
  let mut last := 0
  let mut x := 8
  let mut c : Int := 0
  let intTerm (z : Int) : CommandElabM (TSyntax `term) := do
    if z<0 then `(-$(quote z.natAbs)) else return quote z.natAbs
  for u in points do
    let sample := name "sample" u
    let uq := quote u
    if u≤28672 then
      let e := Nat.log2 (u-last)
      unless last+2^e=u do throwError "sample gap must be a power of two"
      let b := evaluateFast e x
      let xName := mkPrivateName (← getEnv) ((← getCurrNamespace) ++ Name.mkSimple ("x" ++ toString u))
      liftCoreM <| addDecl <| .defnDecl {
        name := xName, levelParams := [], type := mkConst ``Nat,
        value := mkRawNatLit b.last, hints := .abbrev, safety := .safe }
      let y := mkIdent xName
      let recId := name "at" u
      let cq ← intTerm (c+b.change)
      let dq ← intTerm b.change
      elabCommand (← `(private theorem $recId : reached $uq $y $cq :=
        advance $(quote e) (n:=$(quote last)) (d:=$dq) $prev (by decide +kernel)))
      elabCommand (← `(private theorem $sample : sampleBounds $uq :=
        from_credit $recId.2 (by decide +kernel)))
      prev := recId
      last := u
      x := b.last
      c := c+b.change
    else
      let block := name "block" (u/8192)
      unless u%8192=0 do throwError "grid endpoint misses the imported block"
      elabCommand (← `(private theorem $sample : sampleBounds $uq :=
        from_credit $block.2.1 (by decide +kernel)))

  for k in [:16] do
    let u := 25*2^k
    let sample := name "sample" u
    let uq := quote u
    if k≥13 then
      let block := name "block" (u/8192)
      elabCommand (← `(private theorem $sample : sampleBounds $uq :=
        from_credit $block.2.1 (by decide +kernel)))
    else
      let base := 24*2^k
      if base≤28672 then
        let prevId := name "at" base
        elabCommand (← `(private theorem $sample : sampleBounds $uq :=
          from_credit (next_credit (n:=$(quote base)) $(quote k) $prevId.1 $prevId.2)
            (by decide +kernel)))
      else
        let block := name "block" (base/8192)
        elabCommand (← `(private theorem $sample : sampleBounds $uq :=
          from_credit (next_credit (n:=$(quote base)) $(quote k) $block.1 $block.2.1)
            (by decide +kernel)))

certify_grid_counts

/-- Select the previously kernel-checked lemma at a closed sample point. -/
elab "use_grid_bound" : tactic => do
  let goal ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some point := goal.consumeMData.getAppArgs.back? | throwError "missing sample argument in {goal}"
  let reduced ← Lean.Meta.withTransparency .all (Lean.Meta.whnf point)
  let some u ← Lean.Meta.getNatValue? reduced | throwError "sample time is not a numeral"
  let id := mkIdent (Name.mkSimple ("sample" ++ toString u))
  Lean.Elab.Tactic.evalTactic (← `(tactic|exact $id))

private theorem exponent_bound {u k : ℕ} (inGrid :
    u=2^k ∨ u=3*2^k ∨ u=5*2^k ∨ u=7*2^k ∨ u=25*2^k) (limit : u≤1048576) : k≤20 := by
  by_contra! tooLarge
  have big : (2:ℕ)^21≤2^k := Nat.pow_le_pow_right (by decide) tooLarge
  norm_num at big
  omega

/-- The bound holds at every sample on five dyadic rays through round 2^20. -/
private theorem grid_bounds {u : ℕ} (sample : grid u) (limit : u≤1048576) :
    sampleBounds u := by
  obtain ⟨k,points⟩ := sample
  have bound := exponent_bound points limit
  interval_cases k <;> rcases points with h|h|h|h|h <;> subst u <;>
    first | use_grid_bound | norm_num at limit

theorem grid_minimum {u : ℕ} (sample : grid u) (limit : u≤1048576) :
    23*u≤48*evens u := (grid_bounds sample limit).1

private theorem nondiv {p m : ℕ} (prime : p.Prime) (left : ¬p∣m) (two : ¬p∣2) (k : ℕ) :
    (m*2^k)%p≠0 := by
  intro zero
  rcases prime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero zero) with bad|bad
  · exact left bad
  · exact two (prime.dvd_of_dvd_pow bad)

private theorem harmonic_bound {u k m : ℕ} (eq : u=m*2^k) (seen : grid u)
    (limit : u≤1048576) (three : ¬3∣m) (seven : ¬7∣m) : 63*u≤128*evens u := by
  apply (grid_bounds seen limit).2
  · rw [eq]
    exact nondiv (by decide) three (by decide) k
  · rw [eq]
    exact nondiv (by decide) seven (by decide) k

/-- The exact minimum fraction of even heights on the three harmonic rays
through round 2^20 is 63/128, attained at round 128. -/
theorem harmonic_minimum {u : ℕ} (sample : ∃ k : ℕ, u=16*2^k ∨ u=20*2^k ∨ u=25*2^k)
    (limit : u≤1048576) : 63*u≤128*evens u := by
  obtain ⟨k,h|h|h⟩ := sample
  · apply harmonic_bound h _ limit (by decide) (by decide)
    exact ⟨k+4,Or.inl (by rw [h,pow_add]; ring)⟩
  · apply harmonic_bound h _ limit (by decide) (by decide)
    exact ⟨k+2,Or.inr (Or.inr (Or.inl (by rw [h,pow_add]; ring)))⟩
  · exact harmonic_bound h ⟨k,Or.inr (Or.inr (Or.inr (Or.inr h)))⟩ limit (by decide) (by decide)

theorem harmonic_attained : evens 128=63 ∧ 128=16*2^3 := by decide +kernel

/-- The smaller two-ray mesh used for the sharp two-sided frontier. -/
theorem frontier_minimum {u : ℕ} (sample : CheckpointFrontier.sampled u)
    (limit : u≤1048576) : 23*u≤48*evens u := by
  obtain ⟨k,h|h⟩ := sample
  · exact grid_minimum ⟨k,Or.inl h⟩ limit
  · exact grid_minimum ⟨k,Or.inr (Or.inl h)⟩ limit

theorem attained : evens 48=23 ∧ CheckpointFrontier.sampled 48 := by
  exact ⟨by decide +kernel,4,Or.inr rfl⟩

#print axioms harmonic_minimum
#print axioms harmonic_attained
#print axioms grid_minimum
#print axioms frontier_minimum
#print axioms attained

end Antihydra.CheckpointSeed
