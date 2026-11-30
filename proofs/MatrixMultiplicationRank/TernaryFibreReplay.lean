import Std

namespace TernaryFibreReplay

abbrev Word := UInt64
def bit (i : Nat) : Word := (1 : Word) <<< i.toUInt64
structure V where
  one : Word := 0
  two : Word := 0
deriving BEq, Hashable, Inhabited

def V.nonzero (x : V) : Bool := (x.one ||| x.two) != 0
def V.neg (x : V) : V := ⟨x.two,x.one⟩
def V.plus (x y : V) : V :=
  let z := ~~~(x.one ||| x.two)
  let w := ~~~(y.one ||| y.two)
  ⟨(z &&& y.one) ||| (w &&& x.one) ||| (x.two &&& y.two),
   (z &&& y.two) ||| (w &&& x.two) ||| (x.one &&& y.one)⟩

def V.entry (x : V) (k : Nat) : Nat :=
  if (x.one &&& bit k) != 0 then 1 else if (x.two &&& bit k) != 0 then 2 else 0
def V.put (x : V) (i val : Nat) : V :=
  if val==1 then {x with one:=x.one ||| bit i}
  else if val==2 then {x with two:=x.two ||| bit i} else x

def V.norm (x : V) : V :=
  if x.nonzero && x.entry (x.one ||| x.two).log2.toNat == 2 then x.neg else x

structure Basis where
  rows : Array V := Array.replicate 64 {}
  size : Nat := 0
  width : Nat := 0
deriving Inhabited

def Basis.reduce (b : Basis) (x : V) : V := Id.run do
  let mut v := x
  for k in [:b.width] do
    let j := b.width-1-k
    let a := v.entry j
    if a != 0 then
      let r := b.rows[j]!
      if r.nonzero then v := v.plus (if a==1 then r.neg else r)
  return v

def Basis.insert (b : Basis) (x : V) : Basis :=
  let r := b.reduce x
  if !r.nonzero then b else
    let j := (r.one ||| r.two).log2.toNat
    ⟨b.rows.set! j r.norm,b.size+1,max b.width (j+1)⟩

def basisOf (values : Array V) : Basis := values.foldl Basis.insert {}

def compress (rows : Array V) : Nat × Array V := Id.run do
  let mut b : Basis := {}
  let mut out := Array.replicate rows.size ({} : V)
  for j in [:9] do
    let mut v : V := {}
    for k in [:rows.size] do v := v.put k (rows[k]!.entry j)
    let next := b.insert v
    if next.size > b.size then
      for k in [:rows.size] do out := out.set! k (out[k]!.put b.size (v.entry k))
      b := next
  return (b.size,out)

def outer (u v : V) (d e : Nat) : V := Id.run do
  let mut a : Word := 0
  let mut b : Word := 0
  for i in [:d] do
    let val := u.entry i
    if val != 0 then
      let w := if val==1 then v else v.neg
      a := a ||| (w.one <<< (i*e).toUInt64)
      b := b ||| (w.two <<< (i*e).toUInt64)
  return ⟨a,b⟩

def projective (d : Nat) : Array V := Id.run do
  let mut out := #[]
  for j in [1:3^d] do
    let mut n := j
    let mut v : V := {}
    for i in [:d] do
      v := v.put i (n%3)
      n := n/3
    if v==v.norm then out:=out.push v
  return out

structure Fibre where
  point : V
  independent : Array V
deriving Inhabited

structure Outcome where
  codim : Nat
  points : Nat
  planes : Nat
deriving Inhabited, Repr

def replay (original : Array (Array V)) (axis : Nat) (terms : Array Nat) : Except String Outcome := do
  unless axis<3 && terms.size≥2 && terms.all (· < 23) do throw "invalid case"
  let (d,A) := compress (terms.map fun i=>original[(axis+1)%3]![i]!)
  let (e,B) := compress (terms.map fun i=>original[(axis+2)%3]![i]!)
  let (n,C) := compress (terms.map fun i=>original[axis]![i]!)
  unless d*e≤63 do throw "matrix too wide"
  let mut slices : Basis := {}
  for i in [:n] do
    let mut x : V := {}
    for t in [:terms.size] do
      let v:=C[t]!.entry i
      if v != 0 then
        let p:=outer A[t]! B[t]! d e
        x:=x.plus (if v==1 then p else p.neg)
    slices:=slices.insert x
  let s:=slices.size
  let goal:=terms.size-1
  unless s≤goal && goal≤s+2 do throw "outside certified codimension"
  let mut grouped : Std.HashMap V (Array V) := {}
  let right:=projective e
  let left:=projective d
  for a in left do
    for b in right do
      let x:=outer a b d e
      let k:=(slices.reduce x).norm
      grouped:=grouped.insert k ((grouped[k]?.getD #[]).push x)
  let z:=basisOf (grouped[({} : V)]?.getD #[])
  if z.size>=s then throw "the zero fibre spans"
  let mut fibres : Array Fibre := #[]
  let mut index : Std.HashMap V Nat := {}
  let mut best:=z.size
  for (k,pts) in grouped.toList do
    if k.nonzero then
      let independent:=if pts.size==1 then #[z.reduce pts[0]!] else
        (basisOf (pts.map z.reduce)).rows.filter V.nonzero
      index:=index.insert k fibres.size
      fibres:=fibres.push ⟨k,independent⟩
      best:=max best (z.size+independent.size)
  if goal>=s+1 && best>=s+1 then throw "a line fibre spans"
  let mut trials:=0
  if goal==s+2 then
    for i in [:fibres.size] do
      let a:=fibres[i]!
      let ri:=a.independent.size
      if z.size+4*ri<goal then continue
      for j in [:fibres.size] do
        if i==j then continue
        let b:=fibres[j]!
        let rj:=b.independent.size
        if rj>ri || (rj==ri && j<i) || z.size+3*ri+rj<goal then continue
        let k:=index[(a.point.plus b.point).norm]?
        let c:=(k.map fun v=>fibres[v]!.independent).getD #[]
        let rk:=c.size
        if let some l:=k then
          if rk>ri || (rk==ri && l<i) || j>l then continue
        if z.size+2*ri+rj+rk<goal then continue
        let l:=index[(a.point.plus b.point.neg).norm]?
        let h:=(l.map fun v=>fibres[v]!.independent).getD #[]
        if let some t:=l then
          if h.size>ri || (h.size==ri && t<i) || j>t then continue
        if z.size+ri+rj+rk+h.size<goal then continue
        trials:=trials+1
        let ab:=b.independent.foldl Basis.insert (basisOf a.independent)
        let abc:=c.foldl Basis.insert ab
        let all:=h.foldl Basis.insert abc
        if z.size+all.size>=goal then throw "a plane fibre spans"
  return ⟨goal-s,left.size*right.size,trials⟩

def axisLine (line : String) : IO (Array V) := do
  let values:=((line.trim.splitOn " ").map String.toInt!).toArray
  let rat:=values.size==414
  unless rat || values.size==207 do throw (.userError "bad factor row")
  let mut out:=#[]
  for q in [:23] do
    let mut z : V := {}
    for j in [:9] do
      let k:=9*q+j
      let den:=if rat then values[2*k+1]!%3 else 1
      if den==0 then throw (.userError "singular denominator")
      let val:=(values[if rat then 2*k else k]!*den)%3
      z:=z.put j val.toNat
    out:=out.push z
  return out

def run (args : List String) : IO UInt32 := do
  let src ← IO.FS.Handle.mk args[0]! .read
  let idx ← IO.FS.Handle.mk args[1]! .read
  let mut cur ← idx.getLine
  let mut n:=0
  let mut counts:=#[0,0,0]
  let mut points:=0
  let mut trials:=0
  while !cur.isEmpty do
    let header ← src.getLine
    unless header.trim=="3 3 3 23" do throw (.userError "invalid input header")
    let headKey:=toString n++" "
    if cur.startsWith headKey then
      let mut factors:=#[]
      for _ in [:3] do factors:=factors.push (← axisLine (← src.getLine))
      while cur.startsWith headKey do
        let q:=((cur.trim.splitOn " ").map String.toNat!).toArray
        match replay factors q[1]! (q.extract 2 q.size) with
        | .error reason=>throw (.userError s!"{q}: {reason}")
        | .ok o=>
          counts:=counts.set! o.codim (counts[o.codim]!+1)
          points:=points+o.points
          trials:=trials+o.planes
        cur ← idx.getLine
    else
      for _ in [:3] do let _ ← src.getLine
    n:=n+1
  IO.println s!"excluded by quotient dimension {counts}; projective rank-one matrices {points}; distinct rank-eligible plane tests {trials}"
  return 0
end TernaryFibreReplay

def main := TernaryFibreReplay.run
