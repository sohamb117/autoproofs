import Std

namespace FiniteFibreReplay

abbrev Word := UInt64

def bit (i : Nat) : Word := (1 : Word) <<< i.toUInt64
def hasBit (x : Word) (i : Nat) : Bool := (x &&& bit i) != 0

structure Basis where
  rows : Array Word := Array.replicate 64 0
  size : Nat := 0
deriving Inhabited

def Basis.reduce (b : Basis) (x : Word) : Word := Id.run do
  let mut v := x
  for k in [:64] do
    let j := 63-k
    if hasBit v j then v := v ^^^ b.rows[j]!
  return v

def Basis.insert (b : Basis) (x : Word) : Basis := Id.run do
  let r := b.reduce x
  if r == 0 then return b
  for k in [:64] do
    let j := 63-k
    if hasBit r j then return ⟨b.rows.set! j r,b.size+1⟩
  return b

def basisOf (rows : Array Word) : Basis := rows.foldl Basis.insert {}

def projectOriginal (rows : Array Word) : Nat × Array Word := Id.run do
  let mut s : Basis := {}
  let mut cs := Array.replicate rows.size (0 : Word)
  for j in [:9] do
    let mut v : Word := 0
    for t in [:rows.size] do
      if hasBit rows[t]! j then v := v ||| bit t
    let next := s.insert v
    if next.size > s.size then
      for t in [:rows.size] do
        if hasBit v t then cs := cs.set! t (cs[t]! ||| bit s.size)
      s := next
  return (s.size,cs)

def outer (u v : Word) (d e : Nat) : Word := Id.run do
  let mut w : Word := 0
  for i in [:d] do
    if hasBit u i then w := w ||| (v <<< (i*e).toUInt64)
  return w

structure Fibre where
  point : Word
  independent : Array Word
deriving Inhabited

structure Outcome where
  goal : Nat
  slice : Nat
  codim : Nat
  points : Nat
  base : Nat
  one : Nat
  planes : Nat
deriving Inhabited, Repr

def replay (original : Array (Array Word)) (axis : Nat) (terms : Array Nat) : Except String Outcome := do
  unless axis < 3 && terms.size ≥ 2 && terms.all (· < 23) do throw "invalid case"
  let (d,A) := projectOriginal (terms.map fun i=>original[(axis+1)%3]![i]!)
  let (e,B) := projectOriginal (terms.map fun i=>original[(axis+2)%3]![i]!)
  let (n,C) := projectOriginal (terms.map fun i=>original[axis]![i]!)
  unless d*e ≤ 63 do throw "matrix too wide"
  let mut slices : Basis := {}
  for i in [:n] do
    let mut z : Word := 0
    for t in [:terms.size] do
      if hasBit C[t]! i then z := z ^^^ outer A[t]! B[t]! d e
    slices := slices.insert z
  let s := slices.size
  let goal := terms.size-1
  unless s ≤ goal && goal ≤ s+2 do throw "outside certified codimension"
  let mut grouped : Std.HashMap Word (Array Word) := {}
  let mut total := 0
  for i in [1:2^d] do
    for j in [1:2^e] do
      let x := outer i.toUInt64 j.toUInt64 d e
      let k := slices.reduce x
      grouped := grouped.insert k ((grouped[k]?.getD #[]).push x)
      total := total+1
  let z := basisOf (grouped[(0 : Word)]?.getD #[])
  if z.size ≥ s then throw "the zero fibre spans"
  let mut fibres : Array Fibre := #[]
  let mut index : Std.HashMap Word Nat := {}
  let mut best := z.size
  for (k,pts) in grouped.toList do
    if k != 0 then
      let b := basisOf (pts.map z.reduce)
      let independent := b.rows.filter (· != 0)
      index := index.insert k fibres.size
      fibres := fibres.push ⟨k,independent⟩
      best := max best (z.size+b.size)
  if goal ≥ s+1 && best ≥ s+1 then throw "a line fibre spans"
  let mut planes := 0
  if goal == s+2 then
    for a in fibres do
      if z.size+3*a.independent.size < goal then continue
      for b in fibres do
        if a.point == b.point then continue
        let third := index[a.point ^^^ b.point]?
        let c := (third.map fun i => fibres[i]!.independent).getD #[]
        if z.size+a.independent.size+b.independent.size+c.size < goal then continue
        planes := planes+1
        let ab := b.independent.foldl Basis.insert (basisOf a.independent)
        let all := c.foldl Basis.insert ab
        if z.size+all.size ≥ goal then throw "a plane fibre spans"
  return ⟨goal,s,goal-s,total,z.size,best,planes⟩

def axisLine (line : String) : IO (Array Word) := do
  let values := ((line.trim.splitOn " ").map String.toInt!).toArray
  let rat := values.size == 414
  unless rat || values.size == 207 do throw (.userError "bad factor line")
  let mut out := #[]
  for q in [:23] do
    let mut z : Word := 0
    for j in [:9] do
      let k := 9*q+j
      if rat && values[2*k+1]!.natAbs%2==0 then throw (.userError "even denominator")
      if values[if rat then 2*k else k]!.natAbs%2==1 then z := z ||| bit j
    out := out.push z
  return out

def run (args : List String) : IO UInt32 := do
  let src ← IO.FS.Handle.mk args[0]! .read
  let idx ← IO.FS.Handle.mk args[1]! .read
  let mut cur ← idx.getLine
  let mut n := 0
  let mut counts := #[0,0,0]
  let mut points := 0
  let mut tries := 0
  while !cur.isEmpty do
    let header ← src.getLine
    unless header.trim == "3 3 3 23" do throw (.userError "invalid input header")
    let headKey := toString n ++ " "
    if cur.startsWith headKey then
      let mut factors := #[]
      for _ in [:3] do factors := factors.push (← axisLine (← src.getLine))
      while cur.startsWith headKey do
        let q := ((cur.trim.splitOn " ").map String.toNat!).toArray
        match replay factors q[1]! (q.extract 2 q.size) with
        | .error reason => throw (.userError s!"{q}: {reason}")
        | .ok o =>
          counts := counts.set! o.codim (counts[o.codim]!+1)
          points := points+o.points
          tries := tries+o.planes
        cur ← idx.getLine
    else
      for _ in [:3] do let _ ← src.getLine
    n := n+1
  IO.println s!"excluded by quotient dimension {counts}; projective rank-one matrices {points}; ordered plane tests {tries}"
  return 0

end FiniteFibreReplay

def main := FiniteFibreReplay.run
