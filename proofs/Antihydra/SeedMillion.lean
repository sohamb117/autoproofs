import proofs.Antihydra.PrefixCertificate

namespace Antihydra.SeedMillion

open PrefixCertificate

open private valid_evaluate add_steps limited join from proofs.Antihydra.PrefixCertificate

/-- For each residue modulo 256, a 22-bit entry stores the terminal height,
    final credit plus eight, and minimum credit plus eight after eight rounds.
    The packed integer is checked on all residues below. -/
private def byteTable : ℕ := 0x7665e21996366651225935766456258ff4363621f8cf7962b9998935361ce1f86677e122258344660321f80464df72197c8665ea61f79b77ddf613762565d061973574dc45d36f964db6d8d6c977dab61f69831d9be2566b63590a1f62f67d846195ff77d78a195c954d6961959a7655e10d55d64d5022553376544e194fe43535a254d053529d8d49267d1da254687951261942e53502e1f402764f75d93c6664e9e1339674cdde19363234cee2b33874cc3e252fc664b721f2cc74cab21f2965349c21f26777c9159322a31c82a191fd77c7821f1cb44c68e2b19d64c5d21315f64c502191327ac45a1f0fb54c362250ce77c2a98d09067c1d2190627641121f03034c02225003763f6e18fc667bea618f97763de618f6154bcf612f31763c414cef5633b5e1eeca74baaa24e974339ba1ee6731b8fa18e2b6638361edff77b781d2dc55636922ad9b74b5d1d2d5d64b4fa1ed2f74b43e12cfa11b34a2acd077b2a21ec9364b1ce1ec6477b1161ec2e31b01e18bfe77af7592bc254ae8e18b95762dde2ab6444acee24b34632c2e1eaf864ab6224acb792ab618a9257a9c61ea65762905d8a2966282dd29f9762772189c733267e1e99a74a5ca1895e6625021292e79244a128f85323521e8ca74a29cc688c6621c21e86277a10e1e82e31a0161e7ff549f5dd27c2661e962a798779de21275d549cee24732749c31de6f6649b5a186c6631a9a1e6932199aa246677618fe1e62b679832185fb761772185c5549682245977615d18c5594314ea1252c791442244fb43134a244cc6612921848f6311be1e4627911161842a5610221e3fd760f65d23c0660e8e12391748dce24360330cde2a333748c2a122f5690b661e2c7778aa61e2915609b6182617789015222564881e181f976076a1e1c644867a181964305ba1215a6484f22412f76043d8c0f454834e240ca63028dd808d6301b61805e7600fe1802a00000630000

private def lookup (x : ℕ) : Block :=
  let entry := byteTable >>> (22*x)
  ⟨entry % 8192, ((entry >>> 13) % 32 : ℕ) - (8:ℤ),
    ((entry >>> 18) % 16 : ℕ) - (8:ℤ)⟩

private theorem lookup_spec : ∀ r : Fin 256,
    (lookup r).last = (evaluate 3 r).last ∧
    (lookup r).change = (evaluate 3 r).change ∧
    (lookup r).floor = (evaluate 3 r).floor := by decide +kernel

private theorem lookup_eq (x : ℕ) (hx : x < 256) : lookup x = evaluate 3 x := by
  obtain ⟨hl,hc,hf⟩ := lookup_spec ⟨x,hx⟩
  change (lookup x).last = (evaluate 3 x).last at hl
  change (lookup x).change = (evaluate 3 x).change at hc
  change (lookup x).floor = (evaluate 3 x).floor at hf
  calc lookup x = ⟨(lookup x).last, (lookup x).change, (lookup x).floor⟩ := rfl
       _ = ⟨(evaluate 3 x).last, (evaluate 3 x).change, (evaluate 3 x).floor⟩ := by
         rw [hl,hc,hf]
       _ = evaluate 3 x := rfl

/-- The existing binary evaluator with its last three levels replaced by
    a certified table lookup. -/
private def fast : ℕ → ℕ → Block
  | 0, x => if x < 256 then lookup x else evaluate 3 x
  | k+1, x =>
    let n := 2^(k+3)
    let a := limited (fast k) n x
    join a (limited (fast k) n a.last)

private theorem fast_eq (k : ℕ) : fast k = evaluate (k+3) := by
  induction k with
  | zero =>
    funext x
    by_cases h : x < 256 <;> simp [fast,h,lookup_eq]
  | succ k ih =>
    funext x
    simp only [fast,ih,show k+1+3 = (k+3)+1 by omega,evaluate]

private def Reached (n x : ℕ) (c : ℤ) :=
  height n 8 = x ∧ credit n 8 = c ∧ ¬haltedBy n 8

private theorem initial : Reached 0 8 0 := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨t, ht, h⟩
  have : t = 0 := by omega
  simp [this,credit] at h

/-- Check one block and transfer its terminal height, credit and lower bound
    to the entire prefix. Each block can be reduced by the kernel separately. -/
private theorem advance (k : ℕ) {n x y : ℕ} {c d : ℤ} (prev : Reached n x c)
    (checked : (fast k x).last = y ∧ (fast k x).change = d ∧
      -c ≤ (fast k x).floor) : Reached (n+2^(k+3)) y (c+d) := by
  rw [fast_eq k] at checked
  obtain ⟨hpos,hcredit,hsafe⟩ := prev
  obtain ⟨hl,hc,hf⟩ := checked
  obtain ⟨hend,hchange,hfloor⟩ := valid_evaluate (k+3) x
  obtain ⟨h₁,h₂⟩ := add_steps n (2^(k+3)) 8
  rw [hpos,hend,hl] at h₁
  rw [hpos,hcredit,hchange,hc] at h₂
  refine ⟨h₁,h₂,?_⟩
  rintro ⟨t,ht,hneg⟩
  by_cases h : t ≤ n
  · exact hsafe ⟨t,h,hneg⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ t by omega)
    rw [(add_steps n k 8).2,hpos,hcredit] at hneg
    have := hfloor k (by omega)
    omega

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 1048576

/-- Compute candidate endpoints and emit one kernel proof per block.
    The generator supplies numerals only; every block must pass `decide +kernel`. -/
elab "certify_blocks" e:num k:num : command => do
  let intTerm (z : Int) : CommandElabM (TSyntax `term) :=
    if z < 0 then `(-$(quote z.natAbs)) else return quote z.natAbs
  let exponent := e.getNat
  let size := 2^(exponent+3)
  let mut x := 8
  let mut c : Int := 0
  let mut prev := mkIdent `initial
  for i in [:k.getNat] do
    let b := fast exponent x
    let name := mkIdent <| Name.mkSimple ("block" ++ toString (i+1))
    let n := quote ((i+1)*size)
    -- Keep the large terminal height as a kernel numeral throughout.
    let yName := mkPrivateName (← getEnv)
      ((← getCurrNamespace) ++ Name.mkSimple ("endpoint" ++ toString (i+1)))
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
    elabCommand (← `(private theorem $name : Reached $n $y $credit :=
      advance $e (n := $(quote (i*size))) (d := $delta) $prev (by decide +kernel)))
    if (i+1)%16 = 0 then IO.eprintln s!"Checked {i+1} of {k.getNat} blocks"
    prev := name
    x := b.last
    c := c+b.change

certify_blocks 10 128

/-- The first 1,048,576 rounds keep every prefix credit nonnegative and
    finish with 522,584 units of credit. -/
theorem summary : ¬haltedBy 1048576 8 ∧ credit 1048576 8 = 522584 :=
  ⟨block128.2.2, block128.2.1⟩

/-- The first 1,048,576 orbit heights include exactly 523,720 evens. -/
theorem even_count : evens 1048576 = 523720 := by
  have h := summary.2
  rw [credit_eq_evens] at h
  omega

/-- Every starting height congruent to 8 modulo 2^1048576 survives the
    next 522,584 rounds as well, even if it spends one credit each round. -/
theorem uniform_extension (s : ℕ) : ¬haltedBy 1571160 (8+2^1048576*s) := by
  have hc : credit 1048576 8 = (522584:ℕ) := summary.2
  exact (exact_horizon summary.1 hc).1 522584 le_rfl s

/-- Every seed-8 prefix up to the extended horizon meets the one-third
    even-height threshold. -/
theorem prefix_bound {n : ℕ} (hn : n ≤ 1571160) : n ≤ 3*evens n := by
  have safe := uniform_extension 0
  simp only [Nat.mul_zero, Nat.add_zero] at safe
  have hc : 0 ≤ credit n 8 := le_of_not_gt (fun h => safe ⟨n,hn,h⟩)
  rw [credit_eq_evens] at hc
  omega

#print axioms summary
#print axioms prefix_bound

end Antihydra.SeedMillion
