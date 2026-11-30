import proofs.LogRank.SignedPivotCover
import proofs.LogRank.SignedCoverOutput
import proofs.LogRank.DensePrimeTerminal
import proofs.LogRank.DensePrimeDescent

/-! Small average positively oriented rectangle count gives a cheap dense
cell. A fresh signed decomposition and output color may be chosen on each
restriction. -/

namespace LogRank.SignedPivotProtocol

open Matrix Finset UniversalCompletion RankCutProtocol DensePrimeProtocol SignedCoverOutput

variable {X Y I : Type*} [Fintype I] [DecidableEq X] [DecidableEq Y]

def labelBits (k l : ℕ) := l*(4*(k+1))+1
def cellBits (k l : ℕ) := labelBits k l*(2*labelBits k l+1)
def selection (k : ℕ) := (2*(2*k+3))^2
def exponent (k l : ℕ) := Nat.clog 2 (selection k) + cellBits k l

private theorem labels (t k l : ℕ) (count : Fintype.card I ≤ 2^l) (small : t≤4*(k+1)) :
    Fintype.card (SignedPivotCover.Index I t)+1≤2^(labelBits k l) := by
  rw [SignedPivotCover.index_card]
  have chosen := (Nat.choose_le_pow (Fintype.card I) t).trans (Nat.pow_le_pow_left count t)
  rw [←pow_mul] at chosen
  have cap := chosen.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left l small))
  rw [labelBits,pow_succ]
  have := Nat.two_pow_pos (l*(4*(k+1)))
  omega

omit [DecidableEq X] [DecidableEq Y] in
/-- The local signed sum may represent the opposite output color. Its
only required agreement with M is on P times Q. -/
theorem cheap (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (flip : Bool)
    (P : Finset X) (Q : Finset Y) (k l : ℕ) (count : Fintype.card I≤2^l)
    (rep : ∀ x∈P,∀ y∈Q,SignedPivot.value R C neg x y=(if flip then 1-M x y else M x y))
    (small : SignedPivot.mass R C neg P Q≤k*(P.card*Q.card)) :
    ∃ L⊆P,∃ S⊆Q,P.card*Q.card≤selection k*(L.card*S.card) ∧ Works M L S (cellBits k l) := by
  classical
  have bin (x) (hx : x∈P) (y) (hy : y∈Q) :
      SignedPivot.value R C neg x y=0 ∨ SignedPivot.value R C neg x y=1 := by
    rw [rep x hx y hy]
    cases flip <;> rcases binary x y with eq|eq <;> simp [eq]
  obtain ⟨L,subL,S,subS,t,ht,dense,A,B,cover⟩ := SignedPivotCover.dense_on R C neg P Q k bin small
  let U (i : SignedPivotCover.Index I t) (x : L) := A i x.val
  let V (i : SignedPivotCover.Index I t) (y : S) := B i y.val
  have eqn (x : L) (y : S) : ((SignedPivot.hits U V x y).card:ℤ)=SignedPivot.value R C neg x.val y.val :=
    cover _ x.property _ y.property
  have single (x : L) (y : S) : (SignedPivot.hits U V x y).card≤1 := by
    have e := eqn x y
    rcases bin _ (subL x.property) _ (subS y.property) with zero|one <;> omega
  obtain ⟨p,cost,ev⟩ := SignedCoverOutput.protocol U V single (labelBits k l) (labels t k l count ht)
  let color (z : ℤ) := if flip then 1-z else z
  refine ⟨L,subL,S,subS,dense,recolor color p,(recolor_cost color p).le.trans cost,?_⟩
  intro x y
  rw [recolor_eval,ev,eqn,rep _ (subL x.property) _ (subS y.property)]
  cases flip <;> simp [color,sectionMatrix,Matrix.submatrix]

variable [Fintype X] [Fintype Y]

/-- Finite local label budgets allow different signed rectangles, signs
and output color at each restriction. -/
def Local (M : Matrix X Y ℤ) (k l : ℕ) : Prop :=
  ∀ P Q, ∃ n≤2^l, ∃ (R : Fin n→X→Bool) (C : Fin n→Y→Bool) (neg : Fin n→Bool) (flip : Bool),
    (∀ x∈P,∀ y∈Q,SignedPivot.value R C neg x y=(if flip then 1-M x y else M x y)) ∧
    SignedPivot.mass R C neg P Q≤k*(P.card*Q.card)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A single supplied decomposition with a low orientation score gives a
monochromatic rectangle. No conditions on further restrictions enter here. -/
theorem monochrome (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (R : I→X→Bool) (C : I→Y→Bool) (neg : I→Bool) (flip : Bool)
    (P : Finset X) (Q : Finset Y) (k l : ℕ) (count : Fintype.card I≤2^l)
    (rep : ∀ x∈P,∀ y∈Q,SignedPivot.value R C neg x y=(if flip then 1-M x y else M x y))
    (small : SignedPivot.mass R C neg P Q≤k*(P.card*Q.card)) :
    ∃ U⊆P,∃ V⊆Q,∃ c : ℤ,(∀ x∈U,∀ y∈V,M x y=c) ∧
      P.card*Q.card≤2^(exponent k l)*(U.card*V.card) := by
  obtain ⟨L,hL,S,hS,large,work⟩ := cheap M binary R C neg flip P Q k l count rep small
  obtain ⟨U,hU,V,hV,c,mono,frac⟩ := DensePrimeTerminal.monochrome_of_works M L S _ work
  refine ⟨U,hU.trans hL,V,hV.trans hS,c,mono,?_⟩
  have bound := Nat.le_pow_clog (by decide : 1<2) (selection k)
  rw [exponent,pow_add,Nat.mul_assoc]
  exact large.trans (Nat.mul_le_mul bound frac)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem corners (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (k l : ℕ) (localScore : Local M k l) :
    DenseFieldCorners.Corners (fun _ : Unit ↦ ℝ) M (2^(exponent k l)) 2 1 := by
  intro P Q hard
  obtain ⟨n,num,R,C,neg,flip,rep,score⟩ := localScore P Q
  obtain ⟨L,subL,S,subS,den,work⟩ := cheap M binary R C neg flip P Q k l (by simpa using num) rep score
  obtain ⟨U,u,V,v,frac,low⟩ := DensePrimeDescent.terminal_corner M L S (cellBits k l) work
  refine ⟨U,u.trans subL,V,v.trans subS,?_,(),?_⟩
  · have s := Nat.le_pow_clog (by decide : 1<2) (selection k)
    rw [exponent,pow_add,Nat.mul_assoc]
    exact den.trans ((Nat.mul_le_mul s frac))
  · have parent := hard ()
    change 1<rk ℝ M P Q at parent
    change 2*rk ℝ M U V≤(2-1)*rk ℝ M P Q
    omega

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (k l d : ℕ) (localScore : Local M k l) (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d) :
    ∃ p : Protocol X Y,p.cost≤8*(exponent k l+d+1)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,cost,ev⟩ := DenseFieldCorners.real_rank_protocol (fun _ : Unit ↦ ℝ) M binary
    (exponent k l) 2 1 d (by decide) rank (corners M binary k l localScore)
  refine ⟨p,cost.trans_eq ?_,ev⟩
  simp
  ring

end LogRank.SignedPivotProtocol
