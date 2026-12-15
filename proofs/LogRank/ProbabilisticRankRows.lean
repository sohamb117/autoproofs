import proofs.LogRank.ApproximateBinaryPatternCount
import proofs.LogRank.ProbabilisticRankAverage
import proofs.LogRank.SparseBasisZeroCorner

/-! A single distribution on approximants bounds the number of distinct
binary rows. Only errors on a column basis have to be described. -/

namespace LogRank.ProbabilisticRankRows

open Finset Matrix RankCutProtocol UniversalCompletion XorCoverProtocol

variable {X Y J K : Type*} [Fintype X] [Fintype Y] [Fintype J] [Nonempty J] [Field K] [DecidableEq K]

def weight (r e : ℕ) := ∑ j∈range (e+1),r.choose j*2^j

theorem weight_le (r e : ℕ) : weight r e≤(2*(r+1))^e := by
  calc
    _ ≤ ∑ j∈range (e+1),r.choose j*2^e := sum_le_sum (fun j hj ↦
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = 2^e*BasisErrorPatterns.volume r e := by rw [←sum_mul,BasisErrorPatterns.volume,Nat.mul_comm]
    _ ≤ 2^e*(r+1)^e := Nat.mul_le_mul_left _ (BasisErrorPatterns.volume_le r e)
    _ = _ := (mul_pow ..).symm

omit [DecidableEq K] in
/-- A suitably chosen list of rank-many columns distinguishes all
different rows, over the field used for the list. -/
theorem basis (M : Matrix X Y K) : ∃ c:Fin M.rank→Y,∀ x z:X,
    (∀ i,M x (c i)=M z (c i)) → M.row x=M.row z := by
  obtain ⟨c,hc⟩ := ProfileProtocol.spanning_rows M.transpose
  have size := M.rank_transpose
  let e := finCongr size
  refine ⟨fun i ↦ c (e.symm i),?_⟩
  intro x z same
  let V : Submodule K (X→K) := LinearMap.eqLocus
    (LinearMap.proj (R:=K) (φ:=fun _:X ↦ K) x) (LinearMap.proj z)
  have entries (i) : M.transpose.row (c i)∈V := by
    have h := same (e i)
    simpa only [Equiv.symm_apply_apply] using h
  funext y
  exact hc V entries y

/-- A pointwise error guarantee applied to an injectively indexed table
yields one approximant with many close rows. -/
theorem injective_rows (M : Matrix X Y K) (B : J→Matrix X Y K) (a den t e : ℕ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (distinct : Function.Injective M.row)
    (positive : 0<den) (expected : 2*a*Fintype.card Y≤(e+1)*den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ M x y≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) :
    Fintype.card X≤2*(2^t*weight (Fintype.card Y) e) := by
  classical
  let P := (univ : Finset X)
  let Q := (univ : Finset Y)
  obtain ⟨j,low,dense⟩ := ProbabilisticRankAverage.select_rank M B a den t pointwise rankB P Q
  let A := sectionMatrix M P Q
  let C := sectionMatrix (B j) P Q
  have dist : Function.Injective A.row := by
    intro x z eqn
    apply Subtype.ext
    apply distinct
    funext y
    exact congrFun eqn (⟨y,mem_univ _⟩ : Q)
  let f (x:P) := (ApproximateBinaryPatternCount.errorMask A C x).card
  have avg : 2*(∑ x,f x)≤(e+1)*Fintype.card P := by
    have upper := Nat.mul_le_mul_left 2 dense
    change 2*(den*∑ x,f x)≤2*(a*(P.card*Q.card)) at upper
    have cards : Q.card=Fintype.card Y := card_univ
    rw [Fintype.card_coe]
    apply Nat.le_of_mul_le_mul_left (c:=den) _ positive
    calc
      _ = 2*(den*∑ x,f x) := by ring
      _ ≤ _ := upper
      _ = (2*a*Fintype.card Y)*P.card := by rw [cards]; ring
      _ ≤ ((e+1)*den)*P.card := Nat.mul_le_mul_right _ expected
      _ = _ := by ring
  have many := SparseBasisZeroCorner.half_succ f e avg
  have count := ApproximateBinaryPatternCount.count A C (fun x y ↦ binary x.val y.val) dist t e low
  have cap := many.trans (Nat.mul_le_mul_left 2 count)
  simpa only [weight,Fintype.card_coe,P,Q,card_univ] using cap

/-- Pick one representative of every distinct row and restrict to a
column basis before using the approximation family. -/
theorem profiles (M : Matrix X Y K) (B : J→Matrix X Y K) (a den t e : ℕ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (positive : 0<den) (expected : 2*a*M.rank≤(e+1)*den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ M x y≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) :
    (univ.image M.row).card≤2*(2^t*weight M.rank e) := by
  classical
  obtain ⟨c,distinguish⟩ := basis M
  let R := univ.image M.row
  have existsRep (v:R) : ∃ x:X,M.row x=v.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp v.property
    exact ⟨x,hx⟩
  choose rep represents using existsRep
  let A := M.submatrix rep c
  let C (j:J) := (B j).submatrix rep c
  have distinct : Function.Injective A.row := by
    intro v w same
    apply Subtype.ext
    rw [←represents v,←represents w]
    apply distinguish
    exact congrFun same
  have cap := injective_rows A C a den t e (fun v i ↦ binary (rep v) (c i)) distinct positive
    (by simpa only [Fintype.card_fin] using expected) (fun v i ↦ pointwise (rep v) (c i))
    (fun j ↦ (IntegerRankReduction.submatrix_le (B j) rep c).trans (rankB j))
  simpa only [Fintype.card_coe,Fintype.card_fin] using cap

/-- A row label followed by Bob's output bit gives the public protocol. -/
theorem protocol (K : Type*) [Field K] [DecidableEq K] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (B : J→Matrix X Y K) (a den t e h : ℕ)
    (positive : 0<den) (expected : 2*a*(M.map (Int.castRingHom K)).rank≤(e+1)*den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ (M x y:K)≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) (encode : weight (M.map (Int.castRingHom K)).rank e≤2^h) :
    ∃ p : Protocol X Y,p.cost≤t+h+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := M.map (Int.castRingHom K)
  let T := univ.image A.row
  have castBit (x y) : A x y=0 ∨ A x y=1 := by
    rcases binary x y with h|h <;> simp [A,h]
  have cap := profiles A B a den t e castBit positive expected pointwise rankB
  let msg (x : X) : T := ⟨A.row x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  let next (v : T) : Protocol X Y := .bob (fun y ↦ decide (v.val y=1)) (.leaf 1) (.leaf 0)
  have size : Fintype.card T≤2^(t+h+1) := by
    rw [Fintype.card_coe]
    exact cap.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ encode)).trans_eq
      (by rw [pow_succ,pow_add]; ring))
  obtain ⟨p,cost,correct⟩ := announce (t+h+1) 1 size msg next (fun _ ↦ le_rfl)
  refine ⟨p,cost,?_⟩
  intro x y
  rw [correct]
  change (if decide (A x y=1) then (1:ℤ) else 0)=M x y
  rcases binary x y with h|h <;> simp [A,h]

/-- At most one expected error per two basis lists is enough for a
protocol bounded by the approximant rank plus two public bits. -/
theorem rare (K : Type*) [Field K] [DecidableEq K] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (B : J→Matrix X Y K) (a den t : ℕ)
    (positive : 0<den) (expected : 2*a*(M.map (Int.castRingHom K)).rank≤den)
    (pointwise : ∀ x y,den*(univ.filter (fun j ↦ (M x y:K)≠B j x y)).card≤a*Fintype.card J)
    (rankB : ∀ j,(B j).rank≤t) :
    ∃ p : Protocol X Y,p.cost≤t+2 ∧ ∀ x y,p.eval x y=M x y := by
  simpa only [Nat.add_zero] using protocol K M binary B a den t 0 0 positive (by simpa using expected)
    pointwise rankB (by simp [weight])

end LogRank.ProbabilisticRankRows
