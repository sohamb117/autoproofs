import proofs.LogRank.SparseResidualCover
import proofs.LogRank.SparsePivotExponent

/-! A sparse, low-rank matrix over any field can flag every error
of a proposed positive rectangle count. On its large zero rectangle
that count gives a disjoint cover of the desired Boolean output. -/

namespace LogRank.SparseErrorProtocol

open Finset Matrix UniversalCompletion RankCutProtocol

variable {X Y I K : Type*} [Fintype X] [Fintype Y] [Fintype I] [Field K] [DecidableEq K]

def exponent (h k : ℕ) := ResidualCoverProtocol.coverBits h+k+2

/-- No upper bound on the size or signs of nonzero witness entries
enters the theorem. The zero set alone certifies correct prediction. -/
theorem monochrome (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (ref : Y→ℤ) (bit : ∀ y,ref y=0 ∨ ref y=1)
    (A : I→X→Bool) (D : I→Y→Bool) (W : Matrix X Y K)
    (correct : ∀ x y,W x y=0 → ((SignedPivot.hits A D x y).card:ℤ)=if M x y=ref y then 0 else 1)
    (a d u k h : ℕ) (den : 0<d) (sparse : 8*a≤d)
    (density : d*(∑ x,SparsePivotDescent.degree W x)≤a*(Fintype.card X*Fintype.card Y))
    (rank : W.rank≤u) (budget : 16*a*u≤k*d) (labels : Fintype.card I+1≤2^h) :
    ResidualCoverDescent.Mono M (2^(exponent h k)) := by
  obtain ⟨L,Q,rows,cols,zero⟩ := SparsePivotExponent.corner W a d u k den sparse density rank budget
  let R : Matrix X Y ℤ := fun x y ↦ ((SignedPivot.hits A D x y).card:ℤ)-(if M x y=ref y then 0 else 1)
  have works := SparseResidualCover.on_zero M R binary ref bit A D (fun _ _ ↦ rfl) h labels L Q (by
    intro x hx y hy
    exact sub_eq_zero.mpr (correct x y (zero x hx y hy)))
  obtain ⟨P,_,S,_,z,mono,large⟩ := DensePrimeTerminal.monochrome_of_works M L Q _ works
  refine ⟨P,S,z,mono,(Nat.mul_le_mul rows cols).trans ?_⟩
  calc
    _ = 2^(k+2)*(L.card*Q.card) := by rw [show k+2=(k+1)+1 by omega,pow_succ (2:ℕ) (k+1)]; ring
    _ ≤ 2^(k+2)*(2^(ResidualCoverProtocol.coverBits h)*(P.card*S.card)) := Nat.mul_le_mul_left _ large
    _ = _ := by rw [exponent,show ResidualCoverProtocol.coverBits h+k+2=ResidualCoverProtocol.coverBits h+(k+2) by omega,
                     pow_add (2:ℕ) (ResidualCoverProtocol.coverBits h) (k+2)]; ring

/-- For a nonnegative integral residual, its mean bounds the density
of all cells where the proposed disjoint count may fail. -/
theorem of_mass (M R : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (ref : Y→ℤ) (bit : ∀ y,ref y=0 ∨ ref y=1) (A : I→X→Bool) (D : I→Y→Bool)
    (eqn : ∀ x y,((SignedPivot.hits A D x y).card:ℤ)-(if M x y=ref y then 0 else 1)=R x y)
    (a d u k h : ℕ) (den : 0<d) (sparse : 8*a≤d) (nonneg : ∀ x y,0≤R x y)
    (mean : d*(∑ x,∑ y,(R x y).toNat)≤a*(Fintype.card X*Fintype.card Y))
    (rank : (R.map (Int.castRingHom ℝ)).rank≤u) (budget : 16*a*u≤k*d) (labels : Fintype.card I+1≤2^h) :
    ResidualCoverDescent.Mono M (2^(exponent h k)) := by
  classical
  let W := R.map (Int.castRingHom ℝ)
  have count (x) : SparsePivotDescent.degree W x≤∑ y,(R x y).toNat := by
    calc
      _ = ∑ y,if W x y≠0 then (1:ℕ) else 0 := (sum_boole (α:=ℕ) (fun y ↦ W x y≠0) univ).symm
      _ ≤ _ := sum_le_sum (fun y _ ↦ by
        by_cases live : W x y=0
        · simp [live]
        · have nonzero : R x y≠0 := fun z ↦ live (by simp [W,z])
          have := nonneg x y
          simp [live]; omega)
  apply monochrome M binary ref bit A D W _ a d u k h den sparse
    ((Nat.mul_le_mul_left _ (sum_le_sum (fun x _ ↦ count x))).trans mean) rank budget labels
  intro x y zero
  have cast : (R x y:ℝ)=0 := zero
  have vanishes : R x y=0 := by exact_mod_cast cast
  exact sub_eq_zero.mp ((eqn x y).trans vanishes)

/-- A local error witness may overestimate the true error support. -/
def Local (K : Type*) [Field K] [DecidableEq K] (M : Matrix X Y ℤ) (h k : ℕ) : Prop :=
  ∃ (n a d u : ℕ) (A : Fin n→X→Bool) (D : Fin n→Y→Bool) (ref : Y→ℤ) (W : Matrix X Y K),
    (∀ y,ref y=0 ∨ ref y=1) ∧
    (∀ x y,W x y=0 → ((SignedPivot.hits A D x y).card:ℤ)=if M x y=ref y then 0 else 1) ∧
    0<d ∧ 8*a≤d ∧ d*(∑ x,SparsePivotDescent.degree W x)≤a*(Fintype.card X*Fintype.card Y) ∧
    W.rank≤u ∧ 16*a*u≤k*d ∧ n+1≤2^h

theorem protocol (K : Type*) [Field K] [DecidableEq K]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (h k d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk ℝ M P Q → Local K (sectionMatrix M P Q) h k) :
    ∃ p : Protocol X Y,p.cost≤8*(exponent h k+d+1)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  apply ResidualCoverDescent.of_mono M binary _ d rank
  intro P Q hard
  obtain ⟨n,a,den,u,A,D,ref,W,bit,correct,pos,sparse,density,wrank,budget,labels⟩ := localData P Q hard
  exact monochrome _ (fun x y ↦ binary x.val y.val) ref bit A D W correct a den u k h pos sparse
    density wrank budget (by simpa using labels)

end LogRank.SparseErrorProtocol
