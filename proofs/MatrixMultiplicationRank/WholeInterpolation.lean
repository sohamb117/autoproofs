import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace WholeInterpolation
variable {F : Type*} [Field F]

structure Term (F : Type*) where
  w : F
  x : Fin 9 → F
  y : Fin 9 → F
  z : Fin 9 → F

def value (t : Term F) (i j k : Fin 9) := t.w * t.x i * t.y j * t.z k
inductive Axis | x | y | z

def aligned (s t : Term F) : Axis → Prop
  | .x => s.y=t.y ∧ s.z=t.z
  | .y => s.x=t.x ∧ s.z=t.z
  | .z => s.x=t.x ∧ s.y=t.y

def mix (s t : Term F) (q : F) : Axis → Term F
  | .x => ⟨1, fun i => (1-q)*s.w*s.x i+q*t.w*t.x i,s.y,s.z⟩
  | .y => ⟨1, s.x, fun j => (1-q)*s.w*s.y j+q*t.w*t.y j,s.z⟩
  | .z => ⟨1, s.x,s.y, fun k => (1-q)*s.w*s.z k+q*t.w*t.z k⟩

theorem mix_value (s t : Term F) (q : F) (d : Axis) (h : aligned s t d) (i j k : Fin 9) :
    value (mix s t q d) i j k = (1-q)*value s i j k + q*value t i j k := by
  cases d <;> rcases h with ⟨h₁,h₂⟩ <;> simp only [mix,value,h₁,h₂] <;> ring

def realizes {n : Nat} (u : Fin n → Term F) (T : Fin 9 → Fin 9 → Fin 9 → F) :=
  ∀ i j k, ∑ l, value (u l) i j k = T i j k

theorem entire_formula {n : Nat} (a b : Fin n → Term F) (axes : Fin n → Axis) (q : F)
    (T : Fin 9 → Fin 9 → Fin 9 → F) (ha : realizes a T) (hb : realizes b T)
    (h : ∀ i, aligned (a i) (b i) (axes i)) : realizes (fun i=>mix (a i) (b i) q (axes i)) T := by
  intro i j k
  simp only [mix_value _ _ q _ (h _) i j k, Finset.sum_add_distrib, ← Finset.mul_sum, ha i j k, hb i j k]
  ring

theorem remove_zero {n : Nat} (a : Fin (n+1) → Term F) (T : Fin 9 → Fin 9 → Fin 9 → F)
    (ha : realizes a T) (z : Fin (n+1)) (h : ∀ i j k, value (a z) i j k = 0) :
    realizes (fun l => a (z.succAbove l)) T := by
  intro i j k
  have u := ha i j k
  rw [Fin.sum_univ_succAbove _ z, h, zero_add] at u
  exact u

theorem cancelling_parameter (s t : Term F) (different : s.w ≠ t.w)
    (hx:s.x=t.x) (hy:s.y=t.y) (hz:s.z=t.z) (d : Axis) (i j k : Fin 9) :
    value (mix s t (s.w/(s.w-t.w)) d) i j k = 0 := by
  have nz : s.w-t.w ≠0 := sub_ne_zero.mpr different
  have ha : aligned s t d := by cases d <;> simp [aligned,hx,hy,hz]
  rw [mix_value _ _ _ _ ha]
  simp only [value,hx,hy,hz]
  field_simp
  ring

theorem twenty_two (a b : Fin 23 → Term F) (axes : Fin 23 → Axis)
    (T : Fin 9 → Fin 9 → Fin 9 → F) (ha : realizes a T) (hb : realizes b T)
    (h : ∀ i, aligned (a i) (b i) (axes i)) (z : Fin 23) (different : (a z).w ≠ (b z).w)
    (hx : (a z).x=(b z).x) (hy : (a z).y=(b z).y) (hz : (a z).z=(b z).z) :
    ∃ c : Fin 22 → Term F, realizes c T := by
  have m := entire_formula a b axes ((a z).w/((a z).w-(b z).w)) T ha hb h
  exact ⟨_, remove_zero _ T m z (cancelling_parameter (a z) (b z) different hx hy hz (axes z))⟩

theorem flip (a b c d e t : F) : a*b*c+a*d*e=a*(b+t*d)*c+a*d*(e-t*c) := by ring

theorem plus_move (a b c d e f u v : F) (hu : u^2=1) :
    a*b*c+d*e*f=(a+u*d)*b*c+d*e*(f+v*c)-u*d*(b+u*v*e)*c := by
  calc
    _ = a*b*c+d*e*f+(1-u^2)*(d*e*v*c) := by rw [hu]; ring
    _ = _ := by ring

#print axioms twenty_two
#print axioms flip
#print axioms plus_move

def replaceAxis (s : Term F) (d : Axis) (u : Fin 9 → F) : Term F :=
  match d with
  | .x => {s with x:=u}
  | .y => {s with y:=u}
  | .z => {s with z:=u}

def addAxis (s : Term F) (d : Axis) (u : Fin 9 → F) : Term F :=
  match d with
  | .x => {s with x:=s.x+u}
  | .y => {s with y:=s.y+u}
  | .z => {s with z:=s.z+u}

theorem correction (s : Term F) (d : Axis) (u : Fin 9 → F) (i j k : Fin 9) :
    value (addAxis s d u) i j k = value s i j k + value (replaceAxis s d u) i j k := by
  cases d <;> simp only [addAxis, replaceAxis, value, Pi.add_apply] <;> ring

/-- A construction with one arbitrary factor per retained product is equivalent
    to a linear system once the varying factor of each retained product is fixed. -/
theorem deletion_iff (a : Fin 23 → Term F) (T : Fin 9 → Fin 9 → Fin 9 → F) (ha : realizes a T)
    (z : Fin 23) (d : Fin 22 → Axis) (u : Fin 22 → Fin 9 → F) :
    realizes (fun t=>addAxis (a (z.succAbove t)) (d t) (u t)) T ↔
    ∀ i j k, ∑ t, value (replaceAxis (a (z.succAbove t)) (d t) (u t)) i j k = value (a z) i j k := by
  constructor
  · intro hv i j k
    have eq := hv i j k
    have base := ha i j k
    rw [Fin.sum_univ_succAbove _ z] at base
    simp only [correction, Finset.sum_add_distrib] at eq
    rw [← base, add_comm] at eq
    exact add_right_cancel eq
  · intro hc i j k
    have base := ha i j k
    rw [Fin.sum_univ_succAbove _ z] at base
    simp only [correction, Finset.sum_add_distrib, hc, add_comm]
    exact base

#print axioms deletion_iff

/-- Three fixed entries can refute rank one on an entire family of residual matrices. -/
theorem forced_zero {I J : Type*} (M : I → J → F) (i i' : I) (j j' : J)
    (h₁ : M i j' ≠ 0) (h₂ : M i' j ≠ 0) (h₀ : M i j = 0) :
    ¬ ∃ (u : I → F) (v : J → F), ∀ a b, M a b = u a * v b := by
  rintro ⟨u,v,h⟩
  rw [h] at h₁ h₂ h₀
  rcases mul_eq_zero.mp h₀ with bad|bad
  · exact h₁ (by rw [bad,zero_mul])
  · exact h₂ (by rw [bad,mul_zero])

#print axioms forced_zero
end WholeInterpolation
