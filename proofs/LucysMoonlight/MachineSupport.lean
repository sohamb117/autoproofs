import Lean

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license; see LICENSE-BusyLean-Apache-2.0.

Ported from rwst/bbchallenge, commit a9581b904de8f33d757d71a660625a3e7c461d1c:
  BusyLean/BusyLean/Defs.lean
  BusyLean/BusyLean/TapeHelpers.lean
  BusyLean/BusyLean/StreamDefs.lean
  BusyLean/BusyLean/Notation.lean (six state abbreviations only)
Upstream repository: https://github.com/rwst/bbchallenge
Changes: select stream semantics; remove unused utilities and dependencies;
qualify namespace; compile using Lean 4.19 core only.
-/

set_option autoImplicit false
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# BusyLean: Core Turing Machine Definitions

Lightweight infrastructure for Busy Beaver proofs in Lean 4.
Binary alphabet, zipper tape, parametric over state count.
-/

namespace Autoproofs.LucysMoonlight.MachineSupport

/-- Binary tape symbol: `false` = 0 (blank), `true` = 1. Matches bbchallenge convention. -/
abbrev Sym := Bool

/-- Tape head movement direction. -/
inductive Dir where
  | L
  | R
  deriving DecidableEq, Repr, BEq

/-- A Turing machine with `n` non-halt states over binary alphabet.
    Transition returns `none` for halt. -/
structure TM (n : Nat) where
  /-- Transition function: state × symbol → Option (new_state, write_symbol, direction).
      `none` means halt. -/
  tr : Fin n → Sym → Option (Fin n × Sym × Dir)
  deriving Inhabited

/-- Head of a list with default value. Defined directly for optimal `simp` behavior. -/
@[simp]
def listHead {α : Type} (l : List α) (default : α) : α :=
  match l with
  | [] => default
  | a :: _ => a

/-- Tail of a list, returning `[]` for empty. Defined directly for optimal `simp` behavior. -/
@[simp]
def listTail {α : Type} (l : List α) : List α :=
  match l with
  | [] => []
  | _ :: as => as

end Autoproofs.LucysMoonlight.MachineSupport
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# BusyLean: Tape Helper Definitions and Lemmas

Common tape manipulation utilities for BB proofs:
repeated symbols, counting, and simp lemmas.
-/

namespace Autoproofs.LucysMoonlight.MachineSupport

/-- `k` copies of symbol `s`. -/
abbrev repeatSym (s : Sym) (k : Nat) : List Sym := List.replicate k s

/-- `k` copies of `true` (1). -/
abbrev ones (k : Nat) : List Sym := repeatSym true k

/-- `k` copies of `false` (0/blank). -/
abbrev zeros (k : Nat) : List Sym := repeatSym false k

/-- Count leading `true` symbols in a list. -/
def countOnes : List Sym → Nat
  | [] => 0
  | true :: xs => countOnes xs + 1
  | false :: _ => 0

/-- Count leading `false` symbols in a list. -/
def countZeros : List Sym → Nat
  | [] => 0
  | false :: xs => countZeros xs + 1
  | true :: _ => 0

-- Simp lemmas for ones/zeros

@[simp] theorem ones_zero : ones 0 = [] := rfl
@[simp] theorem ones_succ (k : Nat) : ones (k + 1) = true :: ones k := rfl
@[simp] theorem zeros_zero : zeros 0 = [] := rfl
@[simp] theorem zeros_succ (k : Nat) : zeros (k + 1) = false :: zeros k := rfl

-- Fold lemmas: collapse true/false :: (ones/zeros k ++ R) back into ones/zeros (k+1) ++ R.
-- Used by tm_exec to normalize tape representation after step computation.
theorem ones_cons_append (k : Nat) (R : List Sym) :
    true :: (ones k ++ R) = ones (k + 1) ++ R := by rw [ones_succ, List.cons_append]
theorem zeros_cons_append (k : Nat) (R : List Sym) :
    false :: (zeros k ++ R) = zeros (k + 1) ++ R := by rw [zeros_succ, List.cons_append]

@[simp] theorem countOnes_nil : countOnes [] = 0 := rfl
@[simp] theorem countOnes_true (xs : List Sym) :
    countOnes (true :: xs) = countOnes xs + 1 := rfl
@[simp] theorem countOnes_false (xs : List Sym) :
    countOnes (false :: xs) = 0 := rfl
@[simp] theorem countOnes_ones (k : Nat) : countOnes (ones k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

theorem replicate_append {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    simp [List.replicate, List.cons_append, ih, h]

@[simp] theorem ones_append (a b : Nat) :
    ones a ++ ones b = ones (a + b) :=
  replicate_append a b true

@[simp] theorem zeros_append (a b : Nat) :
    zeros a ++ zeros b = zeros (a + b) :=
  replicate_append a b false

-- Commutation: replicate n x ++ x :: L = x :: replicate n x ++ L
@[simp] theorem replicate_cons_comm {α : Type} (n : Nat) (x : α) (L : List α) :
    List.replicate n x ++ x :: L = x :: (List.replicate n x ++ L) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate, List.cons_append, ih]

@[simp] theorem ones_true_cons (n : Nat) (L : List Sym) :
    ones n ++ true :: L = true :: (ones n ++ L) := replicate_cons_comm n true L

@[simp] theorem zeros_false_cons (n : Nat) (L : List Sym) :
    zeros n ++ false :: L = false :: (zeros n ++ L) := replicate_cons_comm n false L

-- listHead / listTail lemmas for common patterns

@[simp] theorem listHead_cons {α : Type} (a : α) (l : List α) (d : α) :
    listHead (a :: l) d = a := rfl

@[simp] theorem listHead_nil {α : Type} (d : α) :
    listHead ([] : List α) d = d := rfl

@[simp] theorem listTail_cons {α : Type} (a : α) (l : List α) :
    listTail (a :: l) = l := rfl

@[simp] theorem listTail_nil {α : Type} :
    listTail ([] : List α) = [] := rfl

@[simp] theorem listHead_zeros (k : Nat) : listHead (zeros k) false = false := by
  cases k <;> rfl

@[simp] theorem listTail_zeros (k : Nat) : listTail (zeros k) = zeros (k - 1) := by
  cases k with | zero => rfl | succ k => rfl

@[simp] theorem listHead_ones (k : Nat) : listHead (ones k) true = true := by
  cases k <;> rfl

@[simp] theorem listTail_ones (k : Nat) : listTail (ones k) = ones (k - 1) := by
  cases k with | zero => rfl | succ k => rfl

-- Bridge theorem: ones k ++ true :: L = ones (k+1) ++ L
@[simp] theorem ones_append_true (k : Nat) (L : List Sym) :
    ones k ++ true :: L = ones (k + 1) ++ L := by
  simp [ones_succ, List.cons_append]

-- listHead/listTail with ones(k+1) prefix — always resolves regardless of tail
@[simp] theorem listHead_ones_succ (k : Nat) (R : List Sym) :
    listHead (ones (k + 1) ++ R) false = true := rfl

@[simp] theorem listTail_ones_succ (k : Nat) (R : List Sym) :
    listTail (ones (k + 1) ++ R) = ones k ++ R := rfl

-- listHead/listTail when ones(m) is followed by false — conditional on m
@[simp] theorem listHead_ones_false (m : Nat) (L : List Sym) :
    listHead (ones m ++ false :: L) false = if m = 0 then false else true := by
  cases m with | zero => rfl | succ m => rfl

@[simp] theorem listTail_ones_false (m : Nat) (L : List Sym) :
    listTail (ones m ++ false :: L) = if m = 0 then L else ones (m-1) ++ false :: L := by
  cases m with | zero => rfl | succ m => rfl

/-! ### Zebra patterns (alternating 01) -/

/-- Alternating `(01)^c` pattern: `[false, true, false, true, …]` of length `2c`. -/
def zebra : Nat → List Sym
  | 0 => []
  | c + 1 => false :: true :: zebra c

@[simp] theorem zebra_zero : zebra 0 = [] := rfl
@[simp] theorem zebra_succ (c : Nat) :
    zebra (c + 1) = false :: true :: zebra c := rfl

theorem zebra_append (a b : Nat) : zebra a ++ zebra b = zebra (a + b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [zebra_succ, List.cons_append, ih, show a + 1 + b = (a + b) + 1 from by omega]

/-- Dual of `zebra_succ`: append a `[false, true]` pair to the *end* of `zebra b`. -/
theorem zebra_succ_append (b : Nat) : zebra (b + 1) = zebra b ++ [false, true] := by
  induction b with
  | zero => rfl
  | succ k ih =>
    show zebra (k + 2) = zebra (k + 1) ++ [false, true]
    rw [show zebra (k + 2) = false :: true :: (zebra k ++ [false, true]) from by
          show false :: true :: zebra (k + 1) = false :: true :: (zebra k ++ [false, true])
          rw [ih]]
    rfl

@[simp] theorem zebra_length (c : Nat) : (zebra c).length = 2 * c := by
  induction c with
  | zero => rfl
  | succ c ih => simp [zebra_succ, ih]; omega

end Autoproofs.LucysMoonlight.MachineSupport
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
Infinite binary tape semantics and elementary tape lemmas, adapted from BusyLean.
A half tape is a function `Nat → Bool`; its first entry is next to the head.
The halting state is absorbing, so reaching a live configuration certifies that
no earlier step halted.
-/

namespace Autoproofs.LucysMoonlight.MachineSupport

/-! ### Side (infinite half-tape) -/

/-- An infinite half-tape: `Nat → Sym`. Index 0 is closest to the head. -/
abbrev Side := Nat → Sym

namespace Side

/-- The blank side: all false (0). Equivalent to BusyCoq's `const 0`. -/
def blank : Side := fun _ => false

/-- Prepend a symbol to a side. -/
def cons (x : Sym) (s : Side) : Side
  | 0 => x
  | n + 1 => s n

/-- Head of a side (index 0). -/
abbrev head (s : Side) : Sym := s 0

/-- Tail of a side (shift by 1). -/
def tail (s : Side) : Side := fun n => s (n + 1)

/-- Prepend a list of symbols to a side. -/
def prepend : List Sym → Side → Side
  | [], s => s
  | x :: xs, s => cons x (prepend xs s)

/-! #### Simp lemmas -/

@[simp] theorem cons_zero (x : Sym) (s : Side) : cons x s 0 = x := rfl
@[simp] theorem cons_succ (x : Sym) (s : Side) (n : Nat) : cons x s (n + 1) = s n := rfl

@[simp] theorem head_cons (x : Sym) (s : Side) : head (cons x s) = x := rfl
@[simp] theorem tail_cons (x : Sym) (s : Side) : tail (cons x s) = s := by
  ext n; simp [tail, cons]

@[simp] theorem head_blank : head blank = false := rfl
@[simp] theorem tail_blank : tail blank = blank := by
  ext n; simp [tail, blank]

@[simp] theorem prepend_nil (s : Side) : prepend [] s = s := rfl
@[simp] theorem prepend_cons (x : Sym) (xs : List Sym) (s : Side) :
    prepend (x :: xs) s = cons x (prepend xs s) := rfl

@[simp] theorem head_prepend_cons (x : Sym) (xs : List Sym) (s : Side) :
    head (prepend (x :: xs) s) = x := rfl

@[simp] theorem tail_prepend_cons (x : Sym) (xs : List Sym) (s : Side) :
    tail (prepend (x :: xs) s) = prepend xs s := tail_cons x _

@[simp] theorem prepend_append (xs ys : List Sym) (s : Side) :
    prepend (xs ++ ys) s = prepend xs (prepend ys s) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

-- ones/zeros integration
@[simp] theorem prepend_ones_zero (s : Side) : prepend (ones 0) s = s := rfl
@[simp] theorem prepend_ones_succ (n : Nat) (s : Side) :
    prepend (ones (n + 1)) s = cons true (prepend (ones n) s) := rfl
@[simp] theorem prepend_zeros_zero (s : Side) : prepend (zeros 0) s = s := rfl
@[simp] theorem prepend_zeros_succ (n : Nat) (s : Side) :
    prepend (zeros (n + 1)) s = cons false (prepend (zeros n) s) := rfl

-- blank absorption: prepending zeros to blank is still blank
@[simp] theorem prepend_zeros_blank (n : Nat) : prepend (zeros n) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => ext k; cases k <;> simp [ih, blank]

/-- `cons false blank = blank`: consing a `0` onto a blank tape yields blank.  Corollary
    of `prepend_zeros_blank 1`.  Useful whenever a TM writes a `0` into the blank region. -/
@[simp] theorem cons_false_blank : cons false blank = blank :=
  prepend_zeros_blank 1

/-- Pure tape identity: `cons false (tail (zebra k *> blank)) = zebra k *> blank`.
    Holds for both `k = 0` (via blank absorption) and `k ≥ 1` (via zebra structure).
    Used when a TM writes a `0` immediately left of a `zebra k *> blank∞` boundary. -/
theorem cons_false_zebra_blank_tail (k : Nat) :
    cons false (tail (prepend (zebra k) blank)) = prepend (zebra k) blank := by
  cases k with
  | zero =>
    simp only [zebra_zero, prepend_nil, tail_blank]
    exact cons_false_blank
  | succ k' =>
    rw [show prepend (zebra (k' + 1)) blank
           = cons false (cons true (prepend (zebra k') blank)) from rfl,
        tail_cons]

end Side

/-! ### Stream-based configuration -/

/-- Configuration with infinite (stream-based) tapes.
    Equivalent to BusyCoq's `Q * tape` where `tape = side * Sym * side`. -/
structure SConfig (n : Nat) where
  /-- Current state, or `none` if halted -/
  state : Option (Fin n)
  /-- Tape cells to the left of head (index 0 = immediately left) -/
  left  : Side
  /-- Symbol currently under the head -/
  head  : Sym
  /-- Tape cells to the right of head (index 0 = immediately right) -/
  right : Side

@[ext]
theorem SConfig.ext {n : Nat} {c₁ c₂ : SConfig n}
    (hs : c₁.state = c₂.state) (hl : c₁.left = c₂.left)
    (hh : c₁.head = c₂.head) (hr : c₁.right = c₂.right) :
    c₁ = c₂ := by
  cases c₁; cases c₂; simp at *; exact ⟨hs, hl, hh, hr⟩

/-- Whether a stream configuration is halted. -/
def SConfig.halted {n : Nat} (c : SConfig n) : Prop := c.state = none

instance {n : Nat} (c : SConfig n) : Decidable c.halted :=
  inferInstanceAs (Decidable (c.state = none))

/-! ### Step and Run -/

/-- Execute one step on a stream configuration. -/
@[simp]
def sstep {n : Nat} (tm : TM n) (c : SConfig n) : SConfig n :=
  match c.state with
  | none => c
  | some q =>
    match tm.tr q c.head with
    | none => { state := none, left := c.left, head := c.head, right := c.right }
    | some (q', w, d) =>
      match d with
      | Dir.R =>
        { state := some q',
          left := Side.cons w c.left,
          head := c.right.head,
          right := c.right.tail }
      | Dir.L =>
        { state := some q',
          left := c.left.tail,
          head := c.left.head,
          right := Side.cons w c.right }

/-- Run the machine for `k` steps on a stream configuration. -/
def srun {n : Nat} (tm : TM n) (c : SConfig n) : Nat → SConfig n
  | 0 => c
  | k + 1 => srun tm (sstep tm c) k

/-! ### Run lemmas -/

@[simp]
theorem srun_zero {n : Nat} (tm : TM n) (c : SConfig n) : srun tm c 0 = c := rfl

theorem srun_succ {n : Nat} (tm : TM n) (c : SConfig n) (k : Nat) :
    srun tm c (k + 1) = srun tm (sstep tm c) k := rfl

theorem srun_add {n : Nat} (tm : TM n) (c : SConfig n) (a b : Nat) :
    srun tm c (a + b) = srun tm (srun tm c a) b := by
  induction a generalizing c with
  | zero => simp [srun]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [show srun tm c (a + 1 + b) = srun tm (sstep tm c) (a + b) from by rw [h1]; rfl]
    rw [show srun tm c (a + 1) = srun tm (sstep tm c) a from rfl]
    exact ih (sstep tm c)

@[simp]
theorem sstep_halted {n : Nat} (tm : TM n) (c : SConfig n) (h : c.halted) :
    sstep tm c = c := by
  simp [sstep, SConfig.halted] at *; simp [h]

theorem srun_halted {n : Nat} (tm : TM n) (c : SConfig n) (h : c.halted) (k : Nat) :
    srun tm c k = c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [srun_succ, sstep_halted tm c h]; exact ih c h

@[simp]
theorem srun_one {n : Nat} (tm : TM n) (c : SConfig n) : srun tm c 1 = sstep tm c := rfl
def sinitConfig (n : Nat) (h : 0 < n := by omega) : SConfig n where
  state := some ⟨0, h⟩
  left := Side.blank
  head := false
  right := Side.blank
scoped notation "blank∞" => Side.blank
scoped infixr:25 " *> " => Side.prepend
end Autoproofs.LucysMoonlight.MachineSupport

namespace Autoproofs.LucysMoonlight.MachineSupport
abbrev stA : Fin 6 := ⟨0, by omega⟩
abbrev stB : Fin 6 := ⟨1, by omega⟩
abbrev stC : Fin 6 := ⟨2, by omega⟩
abbrev stD : Fin 6 := ⟨3, by omega⟩
abbrev stE : Fin 6 := ⟨4, by omega⟩
abbrev stF : Fin 6 := ⟨5, by omega⟩
end Autoproofs.LucysMoonlight.MachineSupport

