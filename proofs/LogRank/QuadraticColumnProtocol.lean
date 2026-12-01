import proofs.LogRank.QuadraticCoefficientSpace
import proofs.LogRank.SignSubspaceLookup

/-! Bounds for sign columns from constant quadratic relations among a basis
of the column space. Each coordinate may contribute a different dimension. -/

namespace LogRank.QuadraticColumnProtocol

open Matrix Finset Submodule UniversalCompletion MultiplicativeFoldProtocol
open QuadraticCoefficientSpace

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

/-- An actual column basis expressed in the coordinates of the evaluation map. -/
theorem basis (S : Matrix X Y ℝ) : ∃ f : Fin S.rank → Y,
    ∀ y, S.col y ∈ LinearMap.range (eval (fun i ↦ S.col (f i))) := by
  classical
  obtain ⟨g,span⟩ := ProfileProtocol.spanning_rows S.transpose
  let e : Fin S.rank ≃ Fin S.transpose.rank := finCongr S.rank_transpose.symm
  let f (i : Fin S.rank) := g (e i)
  refine ⟨f,?_⟩
  apply span
  intro j
  refine ⟨Pi.single (e.symm j) 1,?_⟩
  funext x
  simp [eval,Pi.single_apply,Matrix.row_apply,Matrix.col_apply,f]

omit [Fintype X] [Fintype Y] in
theorem entry_square (M : Matrix X Y ℤ) (x : X) (y : Y) : (signMatrix M x y)^2=1 := by
  change (XorCoverProtocol.phase (XorCoverProtocol.rowBits M x y))^2=1
  unfold XorCoverProtocol.phase
  split <;> norm_num

omit [Fintype X] [Fintype Y] in
theorem cover [Nonempty X] (M : Matrix X Y ℤ) (f : I→Y)
    (spans : ∀ y, (signMatrix M).col y ∈ LinearMap.range (eval (fun i ↦ (signMatrix M).col (f i)))) :
    ∀ y, ∃ i, (signMatrix M).col y ∈
      (pivotSpace (fun j ↦ (signMatrix M).col (f j)) i).map (eval (fun j ↦ (signMatrix M).col (f j))) := by
  classical
  let C (i : I) := (signMatrix M).col (f i)
  intro y
  obtain ⟨a,ha⟩ := spans y
  have someNonzero : ∃ i, a i ≠ 0 := by
    by_contra! zero
    have aeq : a=0 := funext zero
    rw [aeq,map_zero] at ha
    let x := Classical.choice (inferInstance : Nonempty X)
    have hx := congrFun ha x
    have sq := entry_square M x y
    change 0=signMatrix M x y at hx
    rw [← hx] at sq
    norm_num at sq
  obtain ⟨i,hi⟩ := someNonzero
  refine ⟨i,a,coefficient_mem C a (fun j x ↦ entry_square M x (f j)) ?_ i hi,ha⟩
  intro x
  change ((eval (fun j ↦ (signMatrix M).col (f j)) a) x)^2=1
  rw [ha]
  exact entry_square M x y

/-- The count uses the individual incident dimensions of the quadratic relation space. -/
theorem count_local [Nonempty X] (M : Matrix X Y ℤ) (f : I→Y)
    (spans : ∀ y, (signMatrix M).col y ∈ LinearMap.range (eval (fun i ↦ (signMatrix M).col (f i)))) :
    (SignSubspaceLookup.columns M).card ≤
      ∑ i, 2^(1+Module.finrank ℝ (localRelations (fun j ↦ (signMatrix M).col (f j)) i)) := by
  classical
  let C (i : I) := (signMatrix M).col (f i)
  exact (SignSubspaceLookup.card_columns_sum M (fun i ↦ (pivotSpace C i).map (eval C))
    (cover M f spans)).trans (sum_le_sum (fun i _ ↦ Nat.pow_le_pow_right (by decide)
      ((Submodule.finrank_map_le _ _).trans (finrank_pivot_le C i))))

/-- Bob's column name and Alice's final output bit. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f : I→Y) (spans : ∀ y, (signMatrix M).col y ∈ LinearMap.range (eval (fun i ↦ (signMatrix M).col (f i))))
    (h : ℕ) (small : ∀ i, Module.finrank ℝ (localRelations (fun j ↦ (signMatrix M).col (f j)) i)≤h) :
    ∃ p : Protocol X Y, p.cost≤Nat.clog 2 (Fintype.card I)+h+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨.leaf 0,Nat.zero_le _,fun x ↦ isEmptyElim x⟩
  | inr inhabited =>
    let C (i : I) := (signMatrix M).col (f i)
    have hdim (i : I) : Module.finrank ℝ ((pivotSpace C i).map (eval C)) ≤ h+1 :=
      (Submodule.finrank_map_le _ _).trans ((finrank_pivot_le C i).trans (by have hh : Module.finrank ℝ (localRelations C i)≤h := small i; omega))
    obtain ⟨p,cost,ok⟩ := SignSubspaceLookup.protocol_clog M binary _ (h+1) (cover M f spans) hdim
    exact ⟨p,by omega,ok⟩

end LogRank.QuadraticColumnProtocol
