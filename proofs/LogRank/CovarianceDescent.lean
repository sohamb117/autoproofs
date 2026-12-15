import proofs.LogRank.ApproximateBlockCorners
import proofs.LogRank.DenseFieldCorners
import Mathlib.Data.Nat.Log

/-! Row-constant corners of restrictions give an adaptive deterministic
protocol. The sets returned for a restriction may use its subtype row
and column labels. -/

namespace LogRank.CovarianceDescent

open Finset Matrix RankCutProtocol RankWidthDrop UniversalCompletion

variable {X Y K : Type*}

/-- A local corner has at least 1/(2t) of the rows and 1/b of the
columns. The retained entries may differ between columns. -/
def RowCorner [Fintype X] [Fintype Y] (M : Matrix X Y K) (b t : ℕ) : Prop :=
  ∃ L : Finset X,∃ S : Finset Y,Fintype.card X≤2*t*L.card ∧ Fintype.card Y≤b*S.card ∧
    ∀ y∈S,∀ x∈L,∀ z∈L,M x y=M z y

/-- Equal rows factor through a matrix with one column. This covers
empty row and column sets as well. -/
theorem rank_one [Field K] (M : Matrix X Y K) (L : Finset X) (S : Finset Y)
    (agree : ∀ y∈S,∀ x∈L,∀ z∈L,M x y=M z y) : (sectionMatrix M L S).rank≤1 := by
  classical
  let f (y : S) : K := if h : L.Nonempty then M h.choose y.val else 0
  have row (x : L) (y : S) : M x.val y.val=f y := by
    have h : L.Nonempty := ⟨x.val,x.property⟩
    simpa only [f,dif_pos h] using agree y.val y.property x.val x.property h.choose h.choose_spec
  let A : Matrix L Unit K := fun _ _ ↦ 1
  let B : Matrix Unit S K := fun _ y ↦ f y
  have factor : sectionMatrix M L S=A*B := by
    ext x y
    simpa [A,B,Matrix.mul_apply,sectionMatrix] using row x y
  rw [factor]
  exact (Matrix.rank_mul_le_left ..).trans (A.rank_le_card_width.trans (by simp))

/-- Subtype labels from a local structural theorem can be reused as
actual row and column labels of the ambient matrix. -/
theorem lift_corner [Field K] (M : Matrix X Y K) (P : Finset X) (Q : Finset Y) (b t : ℕ)
    (localCorner : RowCorner (sectionMatrix M P Q) b t) :
    ∃ L⊆P,∃ S⊆Q, P.card*Q.card≤(2*t*b)*(L.card*S.card) ∧ (sectionMatrix M L S).rank≤1 := by
  classical
  obtain ⟨U,V,rows,cols,agree⟩ := localCorner
  let r := Function.Embedding.subtype (fun x ↦ x∈P)
  let c := Function.Embedding.subtype (fun y ↦ y∈Q)
  refine ⟨U.map r,?_,V.map c,?_,?_,?_⟩
  · intro x mem
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp mem
    exact u.property
  · intro y mem
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp mem
    exact v.property
  · rw [Fintype.card_coe] at rows cols
    simp only [Finset.card_map]
    convert Nat.mul_le_mul rows cols using 1; ring
  · apply rank_one
    intro y hy x hx z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact agree v hv u hu w hw

variable [Fintype X] [Fintype Y]

/-- Only restrictions with real rank greater than one require a local
structural certificate. All other restrictions are direct terminals. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (b t a d : ℕ) (density : 2*t*b≤2^a) (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk ℝ M P Q →
      RowCorner (sectionMatrix (M.map (Int.castRingHom ℝ)) P Q) b t) :
    ∃ p : Protocol X Y,p.cost≤8*(a+d+1)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  have corners : DenseFieldCorners.Corners (fun _ : Unit ↦ ℝ) M (2^a) 2 1 := by
    intro P Q large
    have hard := large ()
    obtain ⟨L,hL,S,hS,size,one⟩ := lift_corner (M.map (Int.castRingHom ℝ)) P Q b t (localData P Q hard)
    refine ⟨L,hL,S,hS,size.trans (Nat.mul_le_mul_right _ density),(),?_⟩
    change 2*rk ℝ M L S≤(2-1)*rk ℝ M P Q
    change rk ℝ M L S≤1 at one
    change 1<rk ℝ M P Q at hard
    omega
  obtain ⟨p,cost,correct⟩ := DenseFieldCorners.real_rank_protocol (fun _ : Unit ↦ ℝ) M binary
    a 2 1 d (by decide) rank corners
  refine ⟨p,?_,correct⟩
  simpa only [Fintype.card_unit,Nat.one_mul,Nat.reduceMul,Nat.reduceAdd] using
    cost.trans_eq (by simp only [Fintype.card_unit]; ring :
      (2*(a+d+1))*((2*2)*(Fintype.card Unit*d+1))+(1+1)=8*(a+d+1)*(d+1)+2)

/-- A restriction can have its own pattern table, exceptional rows,
and error budget. The integer labels bound the number of choices that
the input holders could announce. -/
def Predicts (M : Matrix X Y ℝ) (b t : ℕ) : Prop :=
  ∃ (pat : Fin b→X→Fin t) (tag : Y→Fin b) (E : Y→Finset X) (e : ℕ),
    (∀ y,(E y).card≤e) ∧
    (∀ y x,x∉E y → ∀ z,z∉E y → pat (tag y) x=pat (tag y) z → M x y=M z y) ∧
    2*t*M.rank*e≤Fintype.card X

/-- The exact deterministic bound from approximate column-wise
predictions on every rank-greater-than-one restriction. -/
theorem of_predictions (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (b t : ℕ) (positive : 0<b)
    (pred : ∀ (P : Finset X) (Q : Finset Y),1<rk ℝ M P Q →
      Predicts (sectionMatrix (M.map (Int.castRingHom ℝ)) P Q) b t) :
    ∃ p : Protocol X Y,p.cost≤8*(Nat.clog 2 (2*t*b)+Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+1)*
      (Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  apply protocol M binary b t _ _ (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  intro P Q hard
  let A := sectionMatrix (M.map (Int.castRingHom ℝ)) P Q
  have hP : 0<Fintype.card P := by
    have size := A.rank_le_card_height
    change 1<A.rank at hard
    omega
  letI : Nonempty P := Fintype.card_pos_iff.mp hP
  letI : Nonempty (Fin b) := ⟨⟨0,positive⟩⟩
  obtain ⟨pat,tag,E,e,small,predict,budget⟩ := pred P Q hard
  exact ApproximateBlockCorners.corner A pat tag E e b t (Fintype.card_fin b).le
    (fun _ ↦ (Fintype.card_fin t).le) small predict budget

end LogRank.CovarianceDescent
