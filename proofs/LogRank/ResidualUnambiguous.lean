import proofs.LogRank.VarianceBlockApprox
import proofs.LogRank.ProfileProtocol
import proofs.LogRank.SignedPivot
import Mathlib.Tactic

/-! Clean a common slab of rows on which all oriented columns have an
unambiguous cover. The signed discrepancy and the number of differing
blocks use the same row-pattern features. Their difference therefore
has rank at most the total number of pattern labels. -/

namespace LogRank.ResidualUnambiguous

open Finset Matrix SignedPivot VarianceBlockApprox

variable {I X Y : Type*} [Fintype I] {T : I→Type*} [∀ i,Fintype (T i)]

noncomputable def rowMask (pat : ∀ i,X→T i) (v : Σ i,T i) (x : X) : Bool := by
  classical exact decide (pat v.1 x=v.2)

def colMask (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (a : Y→X)
    (v : Σ i,T i) (y : Y) : Bool := decide (H v.1 v.2 y≠H v.1 (pat v.1 (a y)) y)

def live (u v : ℤ) : ℤ := if u=v then 0 else 1

def oriented (M : Matrix X Y ℤ) (a : Y→X) (x : X) (y : Y) : ℤ :=
  if M x y=M (a y) y then 0 else 1

theorem hits_eq (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (a : Y→X) (x : X) (y : Y) :
    ((hits (rowMask pat) (colMask pat H a) x y).card:ℤ)=
      ∑ i,live (H i (pat i x) y) (H i (pat i (a y)) y) := by
  classical
  rw [hits,←Finset.sum_boole (α:=ℤ),Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (pat i x)]
  · by_cases h : H i (pat i x) y=H i (pat i (a y)) y <;> simp [rowMask,colMask,live,h]
  · intro t _ other
    simp [rowMask,Ne.symm other]
  · simp

noncomputable def residual (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (a : Y→X) : Matrix X Y ℤ := fun x y ↦
  ((hits (rowMask pat) (colMask pat H a) x y).card:ℤ)-oriented M a x y

/-- Orienting a Boolean column is a signed difference from its anchor. -/
theorem orient_eq (M : Matrix X Y ℤ) (a : Y→X) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (x : X) (y : Y) :
    oriented M a x y=(1-2*M (a y) y)*(M x y-M (a y) y) := by
  rcases binary x y with u|u <;> rcases binary (a y) y with v|v <;> simp [oriented,u,v]

omit [∀ i,Fintype (T i)] in
private theorem differences (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (x z : X) (y : Y) :
    M x y-M z y=∑ i,(H i (pat i x) y-H i (pat i z) y) := by
  rw [decomp,decomp,sum_sub_distrib]
  ring

variable [Fintype X] [Fintype Y]

omit [Fintype X] in
/-- The residual factors through one row feature per block-pattern label.
This uses the given decomposition of M and holds for every choice of anchors. -/
theorem rank_le (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y) (a : Y→X) :
    ((residual M pat H a).map (Int.castRingHom ℝ)).rank≤Fintype.card (Σ i,T i) := by
  classical
  let U : Matrix X (Σ i,T i) ℝ := fun x v ↦ if pat v.1 x=v.2 then 1 else 0
  let W (i : I) (t : T i) (y : Y) : ℤ :=
    live (H i t y) (H i (pat i (a y)) y) -
      (1-2*M (a y) y)*(H i t y-H i (pat i (a y)) y)
  let V : Matrix (Σ i,T i) Y ℝ := fun v y ↦ (W v.1 v.2 y:ℝ)
  have parts (x : X) (y : Y) : residual M pat H a x y=∑ i,W i (pat i x) y := by
    rw [residual,hits_eq,orient_eq _ _ binary,differences M pat H offset decomp x (a y) y,
      mul_sum,←sum_sub_distrib]
  have factor : (residual M pat H a).map (Int.castRingHom ℝ)=U*V := by
    ext x y
    rw [Matrix.map_apply,parts,map_sum,Matrix.mul_apply,Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    simp [U,V,ite_mul]
  rw [factor]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width U)

omit [Fintype X] [Fintype Y] in
/-- Without two changing blocks the count equals the oriented output. -/
theorem off_bad (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (a : Y→X) (x : X) (y : Y)
    (good : ¬ Bad (fun i z ↦ H i (pat i z) y) x (a y)) : residual M pat H a x y=0 := by
  classical
  rw [residual,hits_eq,sub_eq_zero]
  have eqn := differences M pat H offset decomp x (a y) y
  by_cases move : ∃ i,H i (pat i x) y≠H i (pat i (a y)) y
  · obtain ⟨i,hit⟩ := move
    have others (j : I) (diff : j≠i) : H j (pat j x) y=H j (pat j (a y)) y := by
      by_contra bad
      exact good ⟨j,i,diff,bad,hit⟩
    rw [sum_eq_single i (fun j _ diff ↦ by rw [others j diff,sub_self]) (by simp)] at eqn
    have change : M x y≠M (a y) y := by omega
    rw [sum_eq_single i (fun j _ diff ↦ by simp [live,others j diff]) (by simp)]
    simp [live,hit,oriented,change]
  · push_neg at move
    simp only [move,sub_self,sum_const_zero] at eqn
    have unchanged : M x y=M (a y) y := by omega
    simp [move,live,oriented,unchanged]

/-- Deleting the union of error sets for a basis of columns makes the
whole residual zero on every surviving row. -/
theorem clean_zero {K : Type*} [Field K] (R : Matrix X Y K) (E : Y→Finset X)
    (e : ℕ) (errors : ∀ y,(E y).card≤e) (off : ∀ y x,x∉E y → R x y=0) :
    ∃ L : Finset X,Fintype.card X≤L.card+R.rank*e ∧ ∀ x∈L,∀ y,R x y=0 := by
  classical
  obtain ⟨basis,spans⟩ := ProfileProtocol.spanning_rows R.transpose
  let forbidden := univ.biUnion (fun j ↦ E (basis j))
  have cost : forbidden.card≤R.rank*e := calc
    _ ≤ ∑ j,(E (basis j)).card := card_biUnion_le
    _ ≤ ∑ _ : Fin R.transpose.rank,e := sum_le_sum (fun j _ ↦ errors _)
    _ = R.rank*e := by simp
  refine ⟨univ \ forbidden,?_,?_⟩
  · have cover := card_sdiff_add_card_eq_card (subset_univ forbidden)
    rw [card_univ] at cover
    omega
  · intro x hx y
    let V : Submodule K (X→K) := LinearMap.ker (LinearMap.proj (R:=K) (φ:=fun _ : X ↦ K) x)
    have ok (j : Fin R.transpose.rank) : R.transpose.row (basis j)∈V :=
      off _ x (fun bad ↦ (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,mem_univ _,bad⟩))
    exact spans V ok y

/-- A dense common row slab supports an unambiguous cover of all columns
after Bob's anchor-dependent output flip. Only the mean bad degree B/N
enters the row loss. -/
theorem clean [Nonempty X] (M : Matrix X Y ℤ) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (B : ℕ) (bound : ∀ y,badPairs (fun i x ↦ H i (pat i x) y)≤B) :
    ∃ (a : Y→X) (A : (Σ i,T i)→X→Bool) (D : (Σ i,T i)→Y→Bool) (L : Finset X),
      Fintype.card X≤L.card+Fintype.card (Σ i,T i)*(B/Fintype.card X) ∧
        ∀ x∈L,∀ y,((hits A D x y).card:ℤ)=if M x y=M (a y) y then 0 else 1 := by
  classical
  let h (y : Y) (i : I) (x : X) := H i (pat i x) y
  have pick (y : Y) : ∃ c : X,(neighbors (h y) c).card≤B/Fintype.card X := by
    obtain ⟨c,_,minimal⟩ := (univ:Finset X).exists_min_image (fun x ↦ (neighbors (h y) x).card) univ_nonempty
    refine ⟨c,(Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_⟩
    calc
      _ = ∑ _x : X,(neighbors (h y) c).card := by simp [Nat.mul_comm]
      _ ≤ ∑ x,(neighbors (h y) x).card := sum_le_sum minimal
      _ ≤ B := bound y
  choose a minDeg using pick
  let R := (residual M pat H a).map (Int.castRingHom ℝ)
  obtain ⟨L,large,zero⟩ := clean_zero R (fun y ↦ neighbors (h y) (a y)) _ minDeg (by
    intro y x kept
    have good := off_bad M pat H offset decomp a x y (fun bad ↦ kept ((mem_neighbors ..).mpr bad))
    change ((residual M pat H a x y:ℤ):ℝ)=0
    exact_mod_cast good)
  refine ⟨a,rowMask pat,colMask pat H a,L,
    large.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (rank_le M pat H offset binary decomp a)) _),?_⟩
  intro x hx y
  have value := zero x hx y
  change ((residual M pat H a x y:ℤ):ℝ)=0 at value
  exact sub_eq_zero.mp (show residual M pat H a x y=0 by exact_mod_cast value)

end LogRank.ResidualUnambiguous
