import proofs.LogRank.SignedBlockIsolation
import proofs.LogRank.BlockWalshDesign

/-! A pairwise independent unbiased family of block masks tests
isolation by an exact integer second-moment identity. -/

namespace LogRank.SignedBlockMasks

open Finset SignedPivot SignedBlockIsolation

variable {I W : Type*} [Fintype I] [Fintype W]

def rad (b : Bool) : ℤ := if b then 1 else -1

/-- Balanced block choices and pairwise independent choices, expressed
by the vanishing sums of their Walsh signs. -/
def Design (mask : W→I→Bool) : Prop :=
  (∀ i,∑ z,rad (mask z i)=0) ∧
    ∀ i j,i≠j → ∑ z,rad (mask z i)*rad (mask z j)=0

private theorem parseval {J : Type*} [Fintype J] [DecidableEq J] (phi : W→J→ℤ) (d : J→ℤ)
    (gram : ∀ i j, ∑ z,phi z i*phi z j=if i=j then (Fintype.card W:ℤ) else 0) :
    (∑ z,(∑ i,phi z i*d i)^2)=(Fintype.card W:ℤ)*∑ i,(d i)^2 := by
  classical
  let pair (z : W) (i j : J) := (phi z i*phi z j)*(d i*d j)
  have square (z : W) : (∑ i,phi z i*d i)^2=∑ i,∑ j,pair z i j := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by dsimp [pair]; ring)
  simp_rw [square]
  calc
    _ = ∑ i,∑ z,∑ j,pair z i j := Finset.sum_comm
    _ = ∑ i,∑ j,∑ z,pair z i j := Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := by
      simp only [pair,←Finset.sum_mul,gram,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
        if_true,←pow_two,Finset.mul_sum]

private theorem square_sum (mask : W→I→Bool) (design : Design mask) (d : I→ℤ) (c : ℤ) :
    (∑ z,(c+∑ i,rad (mask z i)*d i)^2)=(Fintype.card W:ℤ)*(c^2+∑ i,(d i)^2) := by
  classical
  let phi (z : W) : Option I→ℤ := Option.elim' 1 (fun i ↦ rad (mask z i))
  let coef : Option I→ℤ := Option.elim' c d
  have gram (i j : Option I) : ∑ z,phi z i*phi z j=if i=j then (Fintype.card W:ℤ) else 0 := by
    cases i with
    | none => cases j with
      | none => simp [phi]
      | some j => simpa [phi] using design.1 j
    | some i => cases j with
      | none => simpa [phi] using design.1 i
      | some j =>
        by_cases eq : i=j
        · subst j
          have norm (z : W) : rad (mask z i)*rad (mask z i)=1 := by cases mask z i <;> decide
          simp [phi,norm]
        · simpa [phi,eq] using design.2 i j eq
  simpa [Fintype.sum_option,phi,coef] using parseval phi coef gram

/-- Exact second moment of the centered integer output of a random
hybrid, as a sum of squares of the block changes and a constant. -/
theorem moment (mask : W→I→Bool) (design : Design mask) (b : ℤ) (d : I→ℤ) :
    (∑ z,(2*(b+∑ i,if mask z i then d i else 0)-1)^2) =
      (Fintype.card W:ℤ)*((2*b-1+∑ i,d i)^2+∑ i,(d i)^2) := by
  classical
  let c := 2*b-1+∑ i,d i
  have eqn (z : W) : c+∑ i,rad (mask z i)*d i=2*(b+∑ i,if mask z i then d i else 0)-1 := by
    have add (i : I) : d i+rad (mask z i)*d i=2*(if mask z i then d i else 0) := by
      cases mask z i <;> simp [rad]; ring
    dsimp only [c]
    rw [add_assoc,←Finset.sum_add_distrib]
    simp_rw [add]
    rw [←Finset.mul_sum]
    ring
  simpa only [eqn] using square_sum mask design d c

/-- Booleanity of all sampled hybrids forces sum of squared block
changes at most one. Integrality then leaves at most one nonzero change. -/
theorem energy [Nonempty W] (mask : W→I→Bool) (design : Design mask) (b : ℤ) (d : I→ℤ)
    (test : ∀ z,let v := b+∑ i,if mask z i then d i else 0; v=0 ∨ v=1) :
    ∑ i,(d i)^2 ≤ 1 := by
  have norm (z : W) : (2*(b+∑ i,if mask z i then d i else 0)-1)^2=1 := by
    rcases test z with t|t <;> change b+(∑ i,if mask z i then d i else 0)=_ at t <;> rw [t] <;> norm_num
  have moments := moment mask design b d
  simp only [norm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at moments
  have pos : 0<(Fintype.card W : ℤ) := by exact_mod_cast Fintype.card_pos
  have eq : (2*b-1+∑ i,d i)^2+∑ i,(d i)^2=1 := by
    apply mul_left_cancel₀ (ne_of_gt pos)
    simpa only [mul_one] using moments.symm
  nlinarith [sq_nonneg (2*b-1+∑ i,d i)]

private theorem single (d : I→ℤ) (small : ∑ j,(d j)^2≤1) (i : I) (active : d i≠0) :
    ∑ j,d j=d i := by
  classical
  rw [Finset.sum_eq_single i]
  · intro j _ diff
    by_contra h
    have subs := Finset.sum_le_sum_of_subset_of_nonneg (s:=({i,j} : Finset I)) (t:=univ)
      (f:=fun u ↦ (d u)^2) (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_insert (by simpa using Ne.symm diff),Finset.sum_singleton] at subs
    have fi : 0<(d i)^2 := sq_pos_of_ne_zero active
    have fj : 0<(d j)^2 := sq_pos_of_ne_zero h
    change (d i)^2+(d j)^2≤∑ u,(d u)^2 at subs
    omega
  · simp

variable {X Y : Type*} {T : I→Type*} [∀ i,Fintype (T i)]

/-- Pairwise independent hybrid tests give the same disjoint positive
cover as singleton isolation. The mask table may depend on the row. -/
theorem cover [Nonempty W] (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (total : ∀ x y,M x y-M base y=∑ i,(H i (pat i x) y-H i (pat i base) y))
    (mask : X→W→I→Bool) (design : ∀ x,Design (mask x))
    (test : ∀ x z y,let v := M base y+∑ i,if mask x z i then H i (pat i x) y-H i (pat i base) y else 0;
      v=0 ∨ v=1) :
    ∃ (A : (Σ i,T i)→X→Bool) (B : (Σ i,T i)→Y→Bool),∀ x y,
      ((hits A B x y).card : ℤ)=change M base x y := by
  apply SignedBlockIsolation.cover M base pat H binary total
  intro i x y
  let d (j : I) := H j (pat j x) y-H j (pat j base) y
  have norm := energy (mask x) (design x) (M base y) d (fun z ↦ test x z y)
  change M base y+d i=0 ∨ M base y+d i=1
  by_cases active : d i=0
  · simpa only [active,add_zero] using binary base y
  · have sum := single d norm i active
    have original := total x y
    change M x y-M base y=∑ j,d j at original
    have eqn : M base y + d i=M x y := by omega
    rw [eqn]
    exact binary x y

/-- Every selected hybrid pattern occurs as an actual row. -/
def Splices (pat : ∀ i,X→T i) (base : X) (mask : X→W→I→Bool) : Prop :=
  ∀ x z,∃ y,∀ i,pat i y=if mask x z i then pat i x else pat i base

theorem of_splicing [Nonempty W] (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i)
    (H : ∀ i,T i→Y→ℤ) (offset : Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (mask : X→W→I→Bool) (design : ∀ x,Design (mask x)) (splices : Splices pat base mask) :
    ∃ (A : (Σ i,T i)→X→Bool) (B : (Σ i,T i)→Y→Bool),∀ x y,
      ((hits A B x y).card : ℤ)=change M base x y := by
  classical
  have total (x : X) (y : Y) : M x y-M base y=∑ i,(H i (pat i x) y-H i (pat i base) y) := by
    rw [decomp,decomp,Finset.sum_sub_distrib]
    ring
  apply cover M base pat H binary total mask design
  intro x z y
  obtain ⟨u,realize⟩ := splices x z
  have term (i : I) : (if mask x z i then H i (pat i x) y-H i (pat i base) y else 0) =
      H i (pat i u) y-H i (pat i base) y := by
    rw [realize]
    cases mask x z i <;> simp
  have eqn : M base y+(∑ i,if mask x z i then H i (pat i x) y-H i (pat i base) y else 0)=M u y := by
    simp_rw [term]
    have e := total u y
    omega
  simpa only [eqn] using binary u y

/-- There is an explicit parity-mask test family with at most 2(b+1)
seeds for b blocks. If every tested hybrid is Boolean, the changes
admit a disjoint cover with one label per local pattern. -/
theorem sparse_test (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (total : ∀ x y,M x y-M base y=∑ i,(H i (pat i x) y-H i (pat i base) y)) :
    ∃ h : ℕ,2^h≤2*(Fintype.card I+1) ∧ ∃ label : I ↪ Finset (Fin h),
    (∀ i,(label i).Nonempty) ∧
    ((∀ x (z : Fin h→Bool) y,let v := M base y+∑ i,
        if BlockWalshDesign.mask (label i) z then H i (pat i x) y-H i (pat i base) y else 0;
        v=0 ∨ v=1) →
      ∃ (A : (Σ i,T i)→X→Bool) (B : (Σ i,T i)→Y→Bool),∀ x y,
        ((hits A B x y).card : ℤ)=change M base x y) := by
  obtain ⟨h,small,label,live,balanced,orthogonal⟩ := BlockWalshDesign.sparse I
  refine ⟨h,small,label,live,?_⟩
  exact cover M base pat H binary total (fun _ z i ↦ BlockWalshDesign.mask (label i) z)
    (fun _ ↦ ⟨balanced,orthogonal⟩)

end LogRank.SignedBlockMasks
