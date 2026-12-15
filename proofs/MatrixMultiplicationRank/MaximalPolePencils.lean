import Mathlib.Data.List.Basic

/-! Exact check of the binary 3×3 pencil arising from three maximally polar terms.
A matrix is stored by its three 3-bit columns in successive base-eight digits. -/
namespace MatrixRank.MaximalPolePencils

def basis : List Nat := [1, 2, 4]

def act (m v : Nat) : Nat :=
  (if v % 2 = 1 then m % 8 else 0) ^^^
  (if v / 2 % 2 = 1 then m / 8 % 8 else 0) ^^^
  (if v / 4 % 2 = 1 then m / 64 % 8 else 0)

def cubeZero (m : Nat) : Bool := basis.all fun v => act m (act m (act m v)) == 0

def wordsVanish (m n : Nat) : Bool :=
  [m,n].all fun x => [m,n].all fun y => [m,n].all fun z =>
    basis.all fun v => act x (act y (act z v)) == 0

def rankTwo (m : Nat) : Bool := ((List.range 8).map (act m)).eraseDups.length == 4

def noCommonKernel (m n : Nat) : Bool :=
  (List.range 8).all fun v => v == 0 || act m v != 0 || act n v != 0

def dot (v w : Nat) : Nat :=
  (v % 2 * (w % 2) + v / 2 % 2 * (w / 2 % 2) + v / 4 % 2 * (w / 4 % 2)) % 2

def fullImageSum (m n : Nat) : Bool :=
  (List.range 8).all fun v => v == 0 ||
    basis.any fun e => dot v (act m e) != 0 || dot v (act n e) != 0

def allowed (m n : Nat) : Bool := wordsVanish m n ||
  (rankTwo m && rankTwo n && rankTwo (m ^^^ n) && noCommonKernel m n && fullImageSum m n)

def nils : List Nat := (List.range 512).filter cubeZero

def audit : Bool := nils.all fun m => nils.all fun n =>
  !cubeZero (m ^^^ n) || allowed m n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : audit = true := by decide +kernel

theorem pencil (m n : Fin 512) (hm : cubeZero m.val = true) (hn : cubeZero n.val = true)
    (hs : cubeZero (m.val ^^^ n.val) = true) : allowed m.val n.val = true := by
  have h := checked
  simp only [audit, List.all_eq_true] at h
  have hm' : m.val ∈ nils := List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt, hm⟩
  have hn' : n.val ∈ nils := List.mem_filter.mpr ⟨List.mem_range.mpr n.isLt, hn⟩
  simpa [hs] using h m.val hm' n.val hn'

def mul (m n : Nat) : Nat :=
  act m (act n 1) + 8 * act m (act n 2) + 64 * act m (act n 4)

def traceOne (m : Nat) : Bool := (m % 2 + m / 16 % 2 + m / 256 % 2) % 2 == 1

/-- The indicated degree-three trace, or both degree-four and degree-six traces, are nonzero. -/
def tracePattern (m n : Nat) : Bool :=
  let mm := mul m m
  let nn := mul n n
  traceOne (mul mm n) || (traceOne (mul mm nn) && traceOne (mul (mul (mul mm n) m) nn))

def traceAudit : Bool := nils.all fun m => nils.all fun n =>
  !cubeZero (m ^^^ n) || !noCommonKernel m n || tracePattern m n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_checked : traceAudit = true := by decide +kernel

theorem small_traces (m n : Fin 512) (hm : cubeZero m.val = true) (hn : cubeZero n.val = true)
    (hs : cubeZero (m.val ^^^ n.val) = true) (hk : noCommonKernel m.val n.val = true) :
    tracePattern m.val n.val = true := by
  have h := trace_checked
  simp only [traceAudit, List.all_eq_true] at h
  have hm' : m.val ∈ nils := List.mem_filter.mpr ⟨List.mem_range.mpr m.isLt, hm⟩
  have hn' : n.val ∈ nils := List.mem_filter.mpr ⟨List.mem_range.mpr n.isLt, hn⟩
  simpa [hs, hk] using h m.val hm' n.val hn'

#print axioms small_traces
#print axioms pencil
end MatrixRank.MaximalPolePencils
