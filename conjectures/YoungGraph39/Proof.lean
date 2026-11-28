import conjectures.YoungGraph39.CarryGraph
import Mathlib.Tactic.LinearCombination

namespace Autoproofs.Young39
open Young
inductive Label | root | o | p | q | a | b | c | d | e
  deriving DecidableEq, Repr

def A (n : ℤ) := n-2
def B (n : ℤ) := n*(n-2)
def C (n : ℤ) := A n+B n
def base (n : ℤ) := n^2-1
def fac (n : ℤ) := n^2-n-1

def node (n : ℤ) : Label → Node
  | .root => .start
  | .o => .pair 0 0
  | .p => .pair 0 (B n)
  | .q => .pair (B n) 0
  | .a => .pair (A n) (A n)
  | .b => .pair (B n) (B n)
  | .c => .pair (C n) (C n)
  | .d => .pair (A n) (C n)
  | .e => .pair (C n) (A n)

def successors : Label → List Label
  | .root => [.p]
  | .o | .q => [.o,.p]
  | .p | .b => [.a,.d]
  | .a | .e => [.q,.b]
  | .c | .d => [.e,.c]

abbrev Arc (i j : Label) := j ∈ successors i

private theorem geometry (n : ℤ) (hn : 3 ≤ n) :
    0 < A n ∧ A n < B n ∧ B n < C n ∧ C n < fac n ∧ fac n < base n ∧
    fac n ≤ 2*B n ∧ fac n ^ 2 - 1 = base n * B n := by
  simp only [A,B,C,base,fac]
  have h := mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ n-2 by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | solve | ring | nlinarith

private theorem lattice {g k b u v s t s₀ t₀ x y x₀ y₀ : ℤ}
    (hk : k ≤ g) (hb : k^2-1 = g*b) (hg : 0 < g)
    (hs : 0 ≤ s ∧ s < k) (hs₀ : 0 ≤ s₀ ∧ s₀ < k)
    (h₁ : k*y+v=x+g*t) (h₂ : k*x+s=y+g*u)
    (h₃ : k*y₀+v=x₀+g*t₀) (h₄ : k*x₀+s₀=y₀+g*u) :
    s = s₀ ∧ ∃ j : ℤ, t = t₀ + b*j := by
  let z := k*(t-t₀)-b*(y-y₀)
  have hz : g*z = s-s₀ := by
    dsimp [z]
    linear_combination (y-y₀)*hb - k*h₁ - h₂ + k*h₃ + h₄
  have zero : z = 0 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with h | h
    · nlinarith [mul_nonneg hg.le (show 0 ≤ -z-1 by omega)]
    · nlinarith [mul_nonneg hg.le (show 0 ≤ z-1 by omega)]
  have eql : k*(t-t₀)-b*(y-y₀)=0 := zero
  refine ⟨by rw [zero, mul_zero] at hz; omega, k*(y-y₀)-g*(t-t₀),?_⟩
  linear_combination k*eql - (t-t₀)*hb

private theorem two_choices {t t₀ b k : ℤ} (h : ∃ j : ℤ, t=t₀+b*j)
    (ht : 0 ≤ t ∧ t < k) (h₀ : 0 ≤ t₀ ∧ t₀ < b) (hk : k ≤ 2*b) :
    t=t₀ ∨ t=t₀+b := by
  obtain ⟨j,hj⟩ := h
  have hb : 0 ≤ b := by omega
  by_cases hneg : j < 0
  · nlinarith [mul_nonneg hb (show 0 ≤ -j-1 by omega)]
  by_cases hbig : 2 ≤ j
  · nlinarith [mul_nonneg hb (show 0 ≤ j-2 by omega)]
  have hj' : j=0 ∨ j=1 := by omega
  rcases hj' with rfl | rfl <;> simp_all

private def low : Label → Label
  | .root | .o | .q => .o
  | .p | .b => .a
  | .a | .e => .q
  | .c | .d => .e
private def high : Label → Label
  | .root | .o | .q => .p
  | .p | .b => .d
  | .a | .e => .b
  | .c | .d => .c

/-- Digit pair on the lower of the two candidate edges, temporarily permitting leading zeros. -/
private def digits (n : ℤ) : Label → ℤ × ℤ
  | .root | .o => (0,0)
  | .p => (0,n-2)
  | .q => (fac n,1)
  | .a => (n-2,0)
  | .b => (fac n,n-1)
  | .c => (n^2-3,n-1)
  | .d => (n-2,n-2)
  | .e => (n^2-3,1)

private theorem row (n : ℤ) (hn : 3 ≤ n) (i : Label) :
    let u := carries (node n i)
    let w := carries (node n (low i))
    let d := digits n i
    0 ≤ w.1 ∧ w.1 < fac n ∧ 0 ≤ w.2 ∧ w.2 < B n ∧
    fac n*d.2+u.2=d.1+base n*w.2 ∧ fac n*d.1+w.1=d.2+base n*u.1 := by
  obtain ⟨ha,hab,hbc,hck,hkg,_,_⟩ := geometry n hn
  cases i <;> dsimp [node,carries,low,digits]
    <;> refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
    <;> simp only [fac,base,A,B,C] <;> ring

private theorem upper_label (n : ℤ) (i : Label) :
    let w := carries (node n (low i))
    node n (high i) = .pair w.1 (w.2+B n) := by
  cases i <;> simp [low,high,node,carries,C]

private theorem lower_label (n : ℤ) (i : Label) :
    let w := carries (node n (low i))
    node n (low i) = .pair w.1 w.2 := by cases i <;> rfl

private theorem from_root_zero (n : ℤ) (hn : 3 ≤ n) :
    ¬ Raw (base n) (fac n) .start (.pair 0 0) := by
  rintro ⟨_,_,_,_,x,y,_,_,_,_,h1,h2,hp⟩
  obtain ⟨hx,hy⟩ := hp rfl
  simp [carries] at h1 h2
  have hk : 2 ≤ fac n := by
    have gg := geometry n hn
    omega
  nlinarith [mul_nonneg (show 0 ≤ fac n-2 by omega) hx.le,
    mul_nonneg (show 0 ≤ fac n-2 by omega) hy.le]

private theorem outgoing (n : ℤ) (hn : 3 ≤ n) (i : Label) (w : Node)
    (h : Raw (base n) (fac n) (node n i) w) :
    ∃ j, Arc i j ∧ w = node n j := by
  cases w with
  | start => exact False.elim h
  | pair s t =>
    obtain ⟨ha,hab,hbc,hck,hkg,h2b,hD⟩ := geometry n hn
    have hedge := h
    obtain ⟨hs,hsk,ht,htk,x,y,_,_,_,_,h1,h2,_⟩ := h
    obtain ⟨hs₀,hsk₀,ht₀,htb₀,h3,h4⟩ := row n hn i
    obtain ⟨heq,hj⟩ := lattice hkg.le hD (by omega) ⟨hs,hsk⟩ ⟨hs₀,hsk₀⟩ h1 h2 h3 h4
    rcases two_choices hj ⟨ht,htk⟩ ⟨ht₀,htb₀⟩ h2b with hl | hh
    · have eq : Node.pair s t = node n (low i) := by rw [heq,hl]; exact (lower_label n i).symm
      cases i with
      | root =>
        have hz : Node.pair s t = .pair 0 0 := eq
        exact False.elim (from_root_zero n hn (hz ▸ hedge))
      | _ => exact ⟨_,by decide,eq⟩
    · exact ⟨high i,by cases i <;> decide,by rw [heq,hh]; exact (upper_label n i).symm⟩

private theorem arc_forward (n : ℤ) (hn : 3 ≤ n) (i j : Label) (h : Arc i j) :
    Raw (base n) (fac n) (node n i) (node n j) := by
  have hquad := mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ n-2 by omega)
  cases i <;> cases j <;> try (exfalso; revert h; decide)
  case root.p =>
    refine ⟨?_,?_,?_,?_,1,n^2 - n - 1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case o.o =>
    refine ⟨?_,?_,?_,?_,0,0,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case o.p =>
    refine ⟨?_,?_,?_,?_,1,n^2 - n - 1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case p.a =>
    refine ⟨?_,?_,?_,?_,0,n - 2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case p.d =>
    refine ⟨?_,?_,?_,?_,1,n^2 - 3,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case q.o =>
    refine ⟨?_,?_,?_,?_,n^2 - n - 1,1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case q.p =>
    refine ⟨?_,?_,?_,?_,n^2 - n,n^2 - n,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case a.q =>
    refine ⟨?_,?_,?_,?_,n - 2,0,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case a.b =>
    refine ⟨?_,?_,?_,?_,n - 1,n^2 - n - 1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case b.a =>
    refine ⟨?_,?_,?_,?_,n^2 - n - 1,n - 1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case b.d =>
    refine ⟨?_,?_,?_,?_,n^2 - n,n^2 - 2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case c.c =>
    refine ⟨?_,?_,?_,?_,n^2 - 2,n^2 - 2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case c.e =>
    refine ⟨?_,?_,?_,?_,n^2 - 3,n - 1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case d.c =>
    refine ⟨?_,?_,?_,?_,n - 1,n^2 - 3,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case d.e =>
    refine ⟨?_,?_,?_,?_,n - 2,n - 2,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case e.q =>
    refine ⟨?_,?_,?_,?_,n^2 - 3,1,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith
  case e.b =>
    refine ⟨?_,?_,?_,?_,n^2 - 2,n^2 - n,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [node,carries,fac,base,A,B,C] <;> first | solve | ring | nlinarith

private theorem injective (n : ℤ) (hn : 3 ≤ n) : Function.Injective (node n) := by
  obtain ⟨ha,hab,hbc,_,_,_,_⟩ := geometry n hn
  intro i j h
  cases i <;> cases j <;> first | rfl | (simp [node] at h <;> omega)

private theorem arc_iff (n : ℤ) (hn : 3 ≤ n) (i j : Label) :
    Raw (base n) (fac n) (node n i) (node n j) ↔ Arc i j := by
  refine ⟨fun h => ?_,arc_forward n hn i j⟩
  obtain ⟨l,hl,he⟩ := outgoing n hn _ _ h
  exact (injective n hn he) ▸ hl

private theorem root_walk (i : Label) : Walk Arc .root i := by
  cases i with
  | root => exact Walk.refl _
  | o => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .a by decide)) (show Arc .a .q by decide)) (show Arc .q .o by decide)
  | p => exact Walk.snoc (Walk.refl _) (show Arc .root .p by decide)
  | q => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .a by decide)) (show Arc .a .q by decide)
  | a => exact Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .a by decide)
  | b => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .a by decide)) (show Arc .a .b by decide)
  | c => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .d by decide)) (show Arc .d .c by decide)
  | d => exact Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .d by decide)
  | e => exact Walk.snoc (Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .d by decide)) (show Arc .d .e by decide)

private theorem to_even (i : Label) (n : ℤ) : ∃ j, Walk Arc i j ∧ EvenPivot (node n j) := by
  cases i with
  | root => exact ⟨.a,Walk.snoc (Walk.snoc (Walk.refl _) (show Arc .root .p by decide)) (show Arc .p .a by decide),rfl⟩
  | o => exact ⟨.o,Walk.refl _,rfl⟩
  | p => exact ⟨.a,Walk.snoc (Walk.refl _) (show Arc .p .a by decide),rfl⟩
  | q => exact ⟨.o,Walk.snoc (Walk.refl _) (show Arc .q .o by decide),rfl⟩
  | a => exact ⟨.a,Walk.refl _,rfl⟩
  | b => exact ⟨.b,Walk.refl _,rfl⟩
  | c => exact ⟨.c,Walk.refl _,rfl⟩
  | d => exact ⟨.c,Walk.snoc (Walk.refl _) (show Arc .d .c by decide),rfl⟩
  | e => exact ⟨.b,Walk.snoc (Walk.refl _) (show Arc .e .b by decide),rfl⟩

private theorem live (n : ℤ) (hn : 3 ≤ n) (i : Label) : Live (base n) (fac n) (node n i) := by
  obtain ⟨j,hj,he⟩ := to_even i n
  exact ⟨(root_walk i).map (node n) (arc_forward n hn _ _ ·),node n j,
    hj.map (node n) (arc_forward n hn _ _ ·),Or.inl he⟩

private theorem all_labels (n : ℤ) (hn : 3 ≤ n) {x : Node}
    (hx : Walk (Raw (base n) (fac n)) .start x) : ∃ i, x=node n i := by
  generalize hs : Node.start = firstNode at hx
  induction hx with
  | refl => exact ⟨.root,hs.symm⟩
  | snoc w e ih =>
    obtain ⟨i,hi⟩ := ih
    rw [hi] at e
    obtain ⟨j,_,hj⟩ := outgoing n hn _ _ e
    exact ⟨j,hj⟩

private noncomputable def enum (n : ℤ) (hn : 3 ≤ n) : Label ≃ Vertex (base n) (fac n) :=
  Equiv.ofBijective (fun i => ⟨node n i,live n hn i⟩) ⟨
    fun _ _ h => injective n hn (congrArg Subtype.val h),
    fun v => by
      obtain ⟨i,hi⟩ := all_labels n hn v.property.1
      exact ⟨i,Subtype.ext hi.symm⟩⟩

private def rev : Label → Label
  | .p => .q | .q => .p | .d => .e | .e => .d | i => i

private theorem flip_label (n : ℤ) (i : Label) : transpose (node n i) = node n (rev i) := by
  cases i <;> rfl

private theorem even_iff (n : ℤ) (hn : 3 ≤ n) (i : Label) :
    EvenPivot (node n i) ↔ EvenPivot (node 3 i) := by
  obtain ⟨ha,hab,hbc,_,_,_,_⟩ := geometry n hn
  cases i <;> simp [node,EvenPivot] <;> norm_num [A,B,C] <;> omega

private theorem odd_iff (n : ℤ) (hn : 3 ≤ n) (i : Label) :
    OddPivot (base n) (fac n) (node n i) ↔ OddPivot (base 3) (fac 3) (node 3 i) := by
  simp only [OddPivot,flip_label,arc_iff n hn,arc_iff 3 (by decide)]
  cases i <;> simp [node]

/-- Kendrick, Journal of Integer Sequences (2015), Conjecture 39. -/
noncomputable def conjecture39 (n : ℤ) (hn : 3 ≤ n) : Iso (n^2-1) (n^2-n-1) 8 5 := by
  change Iso (base n) (fac n) (base 3) (fac 3)
  let e := enum n hn
  let f := enum 3 (by decide)
  refine ⟨e.symm.trans f,?_,?_,?_⟩
  · intro v w
    obtain ⟨i,rfl⟩ := e.surjective v
    obtain ⟨j,rfl⟩ := e.surjective w
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (arc_iff n hn i j).trans (arc_iff 3 (by decide) i j).symm
  · intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact even_iff n hn i
  · intro v
    obtain ⟨i,rfl⟩ := e.surjective v
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact odd_iff n hn i

end Autoproofs.Young39
