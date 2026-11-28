import conjectures.YoungGraph39.CarryGraph
import Mathlib.Tactic.LinearCombination

namespace Autoproofs.Young41
open Young

/-- Bound each coordinate of the integer lattice point using the carry box. -/
private theorem coordinate {k D p q u v z : ℤ} (hd : 0<D) (hp : 0≤p) (hq : 0≤q)
    (hu : -k≤u ∧ u≤k) (hv : -k≤v ∧ v≤k) (size : (p+q)*k<2*D)
    (eq : D*z=p*u-q*v) : -1≤z ∧ z≤1 := by
  have lb : -(p+q)*k≤p*u-q*v := by
    nlinarith [mul_nonneg hp (show 0≤u+k by omega),mul_nonneg hq (show 0≤k-v by omega)]
  have ub : p*u-q*v≤(p+q)*k := by
    nlinarith [mul_nonneg hp (show 0≤k-u by omega),mul_nonneg hq (show 0≤v+k by omega)]
  constructor
  · by_contra! h; nlinarith [mul_nonneg hd.le (show 0≤ -z-2 by omega)]
  · by_contra! h; nlinarith [mul_nonneg hd.le (show 0≤z-2 by omega)]

/-- All other outgoing carry pairs differ from one candidate by one of nine lattice vectors. -/
private theorem lattice (n : ℤ) (hn : 2≤n) {s t s₀ t₀ u v x y x₀ y₀ : ℤ}
    (hs : 0≤s ∧ s<25*n+14) (ht : 0≤t ∧ t<25*n+14)
    (hs₀ : 0≤s₀ ∧ s₀<25*n+14) (ht₀ : 0≤t₀ ∧ t₀<25*n+14)
    (h₁ : (25*n+14)*y+v=x+(30*n+17)*t) (h₂ : (25*n+14)*x+s=y+(30*n+17)*u)
    (h₃ : (25*n+14)*y₀+v=x₀+(30*n+17)*t₀) (h₄ : (25*n+14)*x₀+s₀=y₀+(30*n+17)*u) :
    ∃ i j : ℤ, (-1≤i ∧ i≤1) ∧ (-1≤j ∧ j≤1) ∧
      s-s₀=(5*n-3)*i+(25*n+20)*j ∧ t-t₀=(25*n+9)*i+5*j := by
  let i := 5*(y-y₀)-6*(t-t₀)
  let j := (30*n+11)*(t-t₀)-(25*n+9)*(y-y₀)
  let D := (25*n+14)^2-1
  have hd : 0<D := by dsimp [D]; nlinarith [sq_nonneg n]
  have hS : s-s₀=(5*n-3)*i+(25*n+20)*j := by
    dsimp [i,j]; linear_combination (25*n+14)*h₁+h₂-(25*n+14)*h₃-h₄
  have hT : t-t₀=(25*n+9)*i+5*j := by dsimp [i,j]; ring
  have hI : D*i=(25*n+20)*(t-t₀)-5*(s-s₀) := by rw [hS,hT]; dsimp [D]; ring
  have hJ : D*j=(25*n+9)*(s-s₀)-(5*n-3)*(t-t₀) := by rw [hS,hT]; dsimp [D]; ring
  have sn : -(25*n+14)≤s-s₀ ∧ s-s₀≤25*n+14 := by omega
  have tn : -(25*n+14)≤t-t₀ ∧ t-t₀≤25*n+14 := by omega
  refine ⟨i,j,coordinate hd (by omega) (by decide) tn sn ?_ hI,
    coordinate hd (by omega) (by omega) sn tn ?_ hJ,hS,hT⟩ <;>
    dsimp [D] <;> nlinarith [sq_nonneg n]

inductive Label | root | h | midI | midJ | p | q | bottom | jRev | iRev | hRev | zero
  deriving DecidableEq, Repr

inductive Params | family (n : ℤ) (bound : 2≤n) | reference

def g : Params → ℤ | .family n _ => 30*n+17 | .reference => 36
def k : Params → ℤ | .family n _ => 25*n+14 | .reference => 10

def node : Params → Label → Node
  | _, .root => .start
  | .family n _, .h => .pair (5*n - 3) (25*n + 9)
  | .reference, .h => .pair (9) (8)
  | .family n _, .midI => .pair (10*n + 12) (20*n + 18)
  | .reference, .midI => .pair (1) (4)
  | .family n _, .midJ => .pair (5*n - 5) (15*n + 1)
  | .reference, .midJ => .pair (5) (8)
  | .family n _, .p => .pair (4) (20*n + 16)
  | .reference, .p => .pair (1) (0)
  | .family n _, .q => .pair (20*n + 16) (4)
  | .reference, .q => .pair (0) (1)
  | .family n _, .bottom => .pair (25*n + 13) (25*n + 13)
  | .reference, .bottom => .pair (9) (9)
  | .family n _, .jRev => .pair (15*n + 1) (5*n - 5)
  | .reference, .jRev => .pair (8) (5)
  | .family n _, .iRev => .pair (20*n + 18) (10*n + 12)
  | .reference, .iRev => .pair (4) (1)
  | .family n _, .hRev => .pair (25*n + 9) (5*n - 3)
  | .reference, .hRev => .pair (8) (9)
  | .family _ _, .zero => .pair (0) (0)
  | .reference, .zero => .pair (0) (0)

def successors : Label → List Label
  | .root => [.h]
  | .h => [.midI]
  | .midI => [.midJ]
  | .midJ => [.p]
  | .p => [.q,.bottom]
  | .q => [.jRev]
  | .bottom => [.q,.bottom]
  | .jRev => [.iRev]
  | .iRev => [.hRev]
  | .hRev => [.zero,.h]
  | .zero => [.zero,.h]

abbrev Arc (i j : Label) := j ∈ successors i

private theorem forward (m : Params) (i j : Label) (h : Arc i j) :
    Raw (g m) (k m) (node m i) (node m j) := by
  cases i <;> cases j <;> try (exfalso; revert h; decide)
  case root.h =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,1,30*n + 11,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,2,29,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case h.midI =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,6*n - 3,24*n + 21,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,34,17,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case midI.midJ =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,12*n + 15,18*n + 1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,6,29,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case midJ.p =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,6*n - 5,24*n + 19,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,18,1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case p.q =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,4,4,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> omega
    | reference =>
      refine ⟨?_,?_,?_,?_,4,4,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case p.bottom =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,5,30*n + 15,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,6,33,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case q.jRev =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,24*n + 19,6*n - 5,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,1,18,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case bottom.q =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,30*n + 15,5,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,33,6,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case bottom.bottom =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,30*n + 16,30*n + 16,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,35,35,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case jRev.iRev =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,18*n + 1,12*n + 15,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,29,6,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case iRev.hRev =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,24*n + 21,6*n - 3,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,17,34,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case hRev.h =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,30*n + 12,30*n + 12,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,31,31,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case hRev.zero =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,30*n + 11,1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,29,2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case zero.h =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,1,30*n + 11,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> solve | omega | ring
    | reference =>
      refine ⟨?_,?_,?_,?_,2,29,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]
  case zero.zero =>
    cases m with
    | family n hn =>
      refine ⟨?_,?_,?_,?_,0,0,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try simp [node,carries,g,k]) <;> omega
    | reference =>
      refine ⟨?_,?_,?_,?_,0,0,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [node,carries,g,k]

private def target : Label → Label
  | .root => .h
  | .h => .midI
  | .midI => .midJ
  | .midJ => .p
  | .p => .q
  | .q => .jRev
  | .bottom => .q
  | .jRev => .iRev
  | .iRev => .hRev
  | .hRev => .zero
  | .zero => .zero

private theorem baseline (i : Label) : Arc i (target i) := by cases i <;> decide

private theorem baseline_pair (m : Params) (i : Label) :
    node m (target i) = .pair (carries (node m (target i))).1 (carries (node m (target i))).2 := by
  cases m <;> cases i <;> rfl

private theorem no_zero (g k : ℤ) (hk : 2≤k) : ¬Raw g k .start (.pair 0 0) := by
  rintro ⟨_,_,_,_,x,y,_,_,_,_,h1,h2,hp⟩
  obtain ⟨hx,hy⟩ := hp rfl
  simp [carries] at h1 h2
  nlinarith [mul_nonneg (show 0≤k-2 by omega) hx.le,mul_nonneg (show 0≤k-2 by omega) hy.le]

/-- At base 36, eliminating x determines the first carry modulo 99. -/
private def refCarry (i : Label) (t : Fin 10) : ℤ :=
  (36*(10*(t.val:ℤ)+(carries (node .reference i)).1)-
    10*(carries (node .reference i)).2)%99

private theorem ref_lookup (i : Label) (t : Fin 10) :
    refCarry i t < 10 → (i=.root → refCarry i t≠0 ∨ (t.val:ℤ)≠0) →
    Node.pair (refCarry i t) (t.val:ℤ) ∈ (successors i).map (node .reference) := by
  cases i <;> revert t <;> decide

private theorem outgoing (m : Params) (i : Label) (w : Node)
    (h : Raw (g m) (k m) (node m i) w) : ∃ l, Arc i l ∧ w=node m l := by
  cases w with
  | start => exact False.elim h
  | pair s t =>
    have nz : i=.root → s≠0 ∨ t≠0 := by
      rintro rfl
      by_contra! hzero
      obtain ⟨rfl,rfl⟩ := hzero
      have hk : 2≤k m := by cases m <;> simp [k]; omega
      have hr : node m .root = .start := by cases m <;> rfl
      rw [hr] at h
      exact no_zero _ _ hk h
    obtain ⟨hs,hsk,ht,htk,x,y,hx,hxg,hy,hyg,h1,h2,hstart⟩ := h
    cases m with
    | family n hn =>
      let m := Params.family n hn
      have hb := forward m i (target i) (baseline i)
      rw [baseline_pair] at hb
      obtain ⟨hs₀,hsk₀,ht₀,htk₀,x₀,y₀,_,_,_,_,h3,h4,_⟩ := hb
      obtain ⟨a,b,ha,hb,hS,hT⟩ := lattice n hn ⟨hs,hsk⟩ ⟨ht,htk⟩ ⟨hs₀,hsk₀⟩ ⟨ht₀,htk₀⟩ h1 h2 h3 h4
      dsimp [m] at hS hT
      change s<25*n+14 at hsk
      change t<25*n+14 at htk
      clear h1 h2 h3 h4 hstart
      cases i
      case root =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.h,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case h =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.midI,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case midI =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.midJ,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case midJ =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.p,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case p =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.q,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega) | (refine ⟨.bottom,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case q =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.jRev,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case bottom =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.q,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega) | (refine ⟨.bottom,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case jRev =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.iRev,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case iRev =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.hRev,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case hRev =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.zero,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega) | (refine ⟨.h,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
      case zero =>
        simp [target,node,carries] at hS hT nz
        rcases (show a= -1 ∨ a=0 ∨ a=1 by omega) with rfl | rfl | rfl <;>
          rcases (show b= -1 ∨ b=0 ∨ b=1 by omega) with rfl | rfl | rfl <;>
          first | (exfalso; omega) | (refine ⟨.zero,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega) | (refine ⟨.h,by decide,?_⟩; simp only [node,Node.pair.injEq]; constructor <;> omega)
    | reference =>
      change s<10 at hsk
      change t<10 at htk
      change 10*y+(carries (node .reference i)).2=x+36*t at h1
      change 10*x+s=y+36*(carries (node .reference i)).1 at h2
      let digit : Fin 10 := ⟨t.toNat,by omega⟩
      have hcast : (digit.val:ℤ)=t := by dsimp [digit]; omega
      have eqn : 36*(10*t+(carries (node .reference i)).1)-
          10*(carries (node .reference i)).2=s+y*99 := by omega
      have rem_s : refCarry i digit=s := by unfold refCarry; rw [hcast,eqn]; omega
      have hmem := ref_lookup i digit
      rw [rem_s,hcast] at hmem
      obtain ⟨l,hl,he⟩ := List.mem_map.mp (hmem hsk nz)
      exact ⟨l,hl,he.symm⟩

private theorem injective (m : Params) : Function.Injective (node m) := by
  intro i j h
  cases m <;> cases i <;> cases j <;> first | rfl | (simp [node] at h <;> omega)

private theorem arc_iff (m : Params) (i j : Label) :
    Raw (g m) (k m) (node m i) (node m j) ↔ Arc i j := by
  refine ⟨fun h => ?_,forward m i j⟩
  obtain ⟨l,hl,he⟩ := outgoing m _ _ h
  exact (injective m he) ▸ hl

private theorem root_walk (i : Label) : Walk Arc .root i := by
  cases i with
  | root => exact Walk.refl _
  | h => exact Walk.snoc (Walk.refl _) (show Arc .root .h by decide)
  | midI => exact Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)
  | midJ => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)
  | p => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)
  | q => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .q by decide)
  | bottom => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .bottom by decide)
  | jRev => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .q by decide)) (show Arc .q .jRev by decide)
  | iRev => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .q by decide)) (show Arc .q .jRev by decide)) (show Arc .jRev .iRev by decide)
  | hRev => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .q by decide)) (show Arc .q .jRev by decide)) (show Arc .jRev .iRev by decide)) (show Arc .iRev .hRev by decide)
  | zero => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .q by decide)) (show Arc .q .jRev by decide)) (show Arc .jRev .iRev by decide)) (show Arc .iRev .hRev by decide)) (show Arc .hRev .zero by decide)
private theorem to_even (i : Label) (m : Params) : ∃ j, Walk Arc i j ∧ EvenPivot (node m j) := by
  cases i with
  | root => exact ⟨.bottom, Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .h by decide)) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .bottom by decide), by cases m <;> rfl⟩
  | h => exact ⟨.bottom, Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .h .midI by decide)) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .bottom by decide), by cases m <;> rfl⟩
  | midI => exact ⟨.bottom, Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .midI .midJ by decide)) (show Arc .midJ .p by decide)) (show Arc .p .bottom by decide), by cases m <;> rfl⟩
  | midJ => exact ⟨.bottom, Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .midJ .p by decide)) (show Arc .p .bottom by decide), by cases m <;> rfl⟩
  | p => exact ⟨.bottom, Walk.snoc (Walk.refl _) (show Arc .p .bottom by decide), by cases m <;> rfl⟩
  | q => exact ⟨.zero, Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .q .jRev by decide)) (show Arc .jRev .iRev by decide)) (show Arc .iRev .hRev by decide)) (show Arc .hRev .zero by decide), by cases m <;> rfl⟩
  | bottom => exact ⟨.bottom, Walk.refl _, by cases m <;> rfl⟩
  | jRev => exact ⟨.zero, Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .jRev .iRev by decide)) (show Arc .iRev .hRev by decide)) (show Arc .hRev .zero by decide), by cases m <;> rfl⟩
  | iRev => exact ⟨.zero, Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .iRev .hRev by decide)) (show Arc .hRev .zero by decide), by cases m <;> rfl⟩
  | hRev => exact ⟨.zero, Walk.snoc (Walk.refl _) (show Arc .hRev .zero by decide), by cases m <;> rfl⟩
  | zero => exact ⟨.zero, Walk.refl _, by cases m <;> rfl⟩

private theorem live (m : Params) (i : Label) : Live (g m) (k m) (node m i) := by
  obtain ⟨j,hj,he⟩ := to_even i m
  have hr : node m .root=.start := by cases m <;> rfl
  exact ⟨hr ▸ (root_walk i).map (node m) (forward m _ _ ·),node m j,
    hj.map (node m) (forward m _ _ ·),Or.inl he⟩

private theorem all_labels (m : Params) {x : Node}
    (hx : Walk (Raw (g m) (k m)) .start x) : ∃ i, x=node m i := by
  generalize hs : Node.start = initial at hx
  induction hx with
  | refl => exact ⟨.root,by cases m <;> exact hs.symm⟩
  | snoc w e ih =>
    obtain ⟨i,hi⟩ := ih
    rw [hi] at e
    obtain ⟨j,_,hj⟩ := outgoing m _ _ e
    exact ⟨j,hj⟩

private noncomputable def enum (m : Params) : Label ≃ Vertex (g m) (k m) :=
  Equiv.ofBijective (fun i => ⟨node m i,live m i⟩) ⟨
    fun _ _ h => injective m (congrArg Subtype.val h),fun v => by
      obtain ⟨i,hi⟩ := all_labels m v.property.1
      exact ⟨i,Subtype.ext hi.symm⟩⟩

private def rev : Label → Label
  | .h => .hRev | .hRev => .h | .midI => .iRev | .iRev => .midI
  | .midJ => .jRev | .jRev => .midJ | .p => .q | .q => .p | i => i

private theorem flip_label (m : Params) (i : Label) : transpose (node m i)=node m (rev i) := by
  cases m <;> cases i <;> rfl

private theorem even_iff (m : Params) (i : Label) :
    EvenPivot (node m i) ↔ EvenPivot (node .reference i) := by
  cases m <;> cases i <;> simp [node,EvenPivot] <;> omega

private theorem odd_iff (m : Params) (i : Label) :
    OddPivot (g m) (k m) (node m i) ↔ OddPivot (g .reference) (k .reference) (node .reference i) := by
  simp only [OddPivot,flip_label,arc_iff]
  cases m <;> cases i <;> simp [node]

/-- Kendrick, Journal of Integer Sequences (2015), Conjecture 41. -/
noncomputable def conjecture41 (n : ℤ) (hn : 2≤n) : Iso (17+30*n) (14+25*n) 36 10 := by
  rw [add_comm 17,add_comm 14]
  let m := Params.family n hn
  change Iso (g m) (k m) (g .reference) (k .reference)
  let e := enum m
  let f := enum .reference
  refine ⟨e.symm.trans f,?_,?_,?_⟩
  · intro v w
    obtain ⟨i,rfl⟩ := e.surjective v
    obtain ⟨j,rfl⟩ := e.surjective w
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (arc_iff m i j).trans (arc_iff .reference i j).symm
  · intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact even_iff m i
  · intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact odd_iff m i

end Autoproofs.Young41
