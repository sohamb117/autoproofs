import proofs.LogRank.SignedPivot

/-! If every one-block replacement of a baseline row remains Boolean,
all block changes at a column have the same sign. The Boolean total
allows at most one block to change the output. -/

namespace LogRank.SignedBlockIsolation

open Finset SignedPivot

variable {X Y I : Type*} [Fintype I] {T : I→Type*} [∀ i,Fintype (T i)]

/-- The column bit of the baseline row determines which output is
called a change. -/
def change (M : Matrix X Y ℤ) (base : X) (x : X) (y : Y) : ℤ :=
  if M x y=M base y then 0 else 1

/-- Active labels are the matching row pattern in each block whose
local value differs from the baseline value in the current column. -/
theorem cover (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (total : ∀ x y,M x y-M base y=∑ i,(H i (pat i x) y-H i (pat i base) y))
    (isolated : ∀ i x y,
      M base y+(H i (pat i x) y-H i (pat i base) y)=0 ∨ M base y+(H i (pat i x) y-H i (pat i base) y)=1) :
    ∃ (A : (Σ i,T i)→X→Bool) (B : (Σ i,T i)→Y→Bool),∀ x y,
      ((hits A B x y).card : ℤ)=change M base x y := by
  classical
  let A (v : Σ i,T i) (x : X) := decide (pat v.1 x=v.2)
  let B (v : Σ i,T i) (y : Y) := decide (H v.1 v.2 y≠H v.1 (pat v.1 base) y)
  refine ⟨A,B,?_⟩
  intro x y
  let d (i : I) := H i (pat i x) y-H i (pat i base) y
  let live (i : I) : ℤ := if d i=0 then 0 else 1
  have localCount (i : I) :
      (∑ t : T i,if A ⟨i,t⟩ x=true ∧ B ⟨i,t⟩ y=true then (1:ℤ) else 0)=live i := by
    rw [Finset.sum_eq_single (pat i x)]
    · by_cases same : H i (pat i x) y=H i (pat i base) y <;> simp [A,B,live,d,same,sub_eq_zero]
    · intro t _ other
      simp [A,Ne.symm other]
    · simp
  have card : ((hits A B x y).card : ℤ)=∑ i,live i := by
    rw [hits,←Finset.sum_boole (α:=ℤ),Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ ↦ localCount i)
  have eqn := total x y
  change M x y-M base y=∑ i,d i at eqn
  rw [card]
  rcases binary base y with zero|one
  · have same (i : I) : live i=d i := by
      have l := isolated i x y
      change M base y+d i=0 ∨ M base y+d i=1 at l
      rcases l with l|l
      · have : d i=0 := by omega
        simp [live,this]
      · have : d i=1 := by omega
        simp [live,this]
    conv_lhs => simp only [same]
    rw [←eqn]
    rcases binary x y with z|z <;> simp [change,zero,z]
  · have same (i : I) : live i= -d i := by
      have l := isolated i x y
      change M base y+d i=0 ∨ M base y+d i=1 at l
      rcases l with l|l
      · have : d i= -1 := by omega
        simp [live,this]
      · have : d i=0 := by omega
        simp [live,this]
    conv_lhs => simp only [same,Finset.sum_neg_distrib]
    rw [←eqn]
    rcases binary x y with z|z <;> simp [change,one,z]

/-- Each one-block hybrid is realized by a row with the requested
pattern on that block and the baseline pattern on every other block. -/
def Splices (pat : ∀ i,X→T i) (base : X) : Prop :=
  ∀ i x,∃ z,pat i z=pat i x ∧ ∀ j,j≠i → pat j z=pat j base

/-- Actual row splicing gives a disjoint positive cover of the changes
with one label per local pattern, or sum_i |T_i| labels in total.
The arbitrary column offset cancels in taking differences. -/
theorem of_splicing (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i)
    (H : ∀ i,T i→Y→ℤ) (offset : Y→ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (splices : Splices pat base) :
    ∃ (A : (Σ i,T i)→X→Bool) (B : (Σ i,T i)→Y→Bool),∀ x y,
      ((hits A B x y).card : ℤ)=change M base x y := by
  classical
  have total (x : X) (y : Y) : M x y-M base y=∑ i,(H i (pat i x) y-H i (pat i base) y) := by
    rw [decomp,decomp,Finset.sum_sub_distrib]
    ring
  apply cover M base pat H binary total
  intro i x y
  obtain ⟨z,at_i,rest⟩ := splices i x
  have one := total z y
  rw [Finset.sum_eq_single i] at one
  · rw [at_i] at one
    have eqn : M base y+(H i (pat i x) y-H i (pat i base) y)=M z y := by omega
    rw [eqn]
    exact binary z y
  · intro j _ other
    rw [rest j other,sub_self]
  · simp

end LogRank.SignedBlockIsolation
