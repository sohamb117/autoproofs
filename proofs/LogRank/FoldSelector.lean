import proofs.LogRank.MultiplicativeFoldProtocol
import proofs.LogRank.FoldMatchCount
import proofs.LogRank.FoldMatchedColumns

/-! Product multiplicities among independent columns give a sufficient
rank certificate for an exact one-bit multiplier query. -/

namespace LogRank.FoldSelector

open Matrix Finset MultiplicativeFoldRank MultiplicativeFoldProtocol FoldMatchCount

variable {X Y I K : Type*} [Fintype X] [Fintype Y] [LinearOrder I] [Field K] [DecidableEq K]

omit [Fintype X] in
theorem of_fiber (M : Matrix X Y K) (f : I→Y) (indep : LinearIndependent K (fun i ↦ M.col (f i)))
    (sign : ∀ i x,M x (f i)=1 ∨ M x (f i)= -1) (s : Finset I) (χ : X→K)
    (hχ : χ∈products s (fun i ↦ M.col (f i))) (g : ℕ)
    (gain : M.rank≤g*(fiber s (fun i ↦ M.col (f i)) χ).card) : RowFold M g := by
  classical
  let v := fun i ↦ M.col (f i)
  let F := fiber s v χ
  let ix := (Fintype.equivFin F).symm
  let c (i : Fin (Fintype.card F)) := (ix i).val.1
  let e (i : Fin (Fintype.card F)) := (ix i).val.2
  have square (i x) : M x (f i)*M x (f i)=1 := by rcases sign i x with h|h <;> simp [h]
  have nz (i x) : v i x≠0 := fun h ↦ by simpa [v,show M x (f i)=0 from h] using square i x
  have original := endpoints s v indep.injective nz χ
  let m : Fin (Fintype.card F) ⊕ Fin (Fintype.card F) → F ⊕ F := Sum.map ix ix
  have mj : Function.Injective m := (Equiv.sumCongr ix ix).injective
  have eqn : Sum.elim c e=(Sum.elim (fun p:F ↦ p.val.1) (fun p:F ↦ p.val.2)) ∘ m := by
    funext z
    cases z <;> rfl
  have different : Function.Injective (Sum.elim c e) := eqn ▸ (original.comp mj)
  let tag (x:X) := decide (χ x=1)
  let val (b:Bool) : K := if b then 1 else -1
  have color (x:X) : val (tag x)=χ x := by
    rcases sign_of_product s v sign χ hχ x with h|h
    · simp [val,tag,h]
    · by_cases one : χ x=1
      · simp [val,tag,one]
      · simpa [val,tag,one] using h.symm
  refine ⟨Fintype.card F,f∘c,f∘e,tag,val,?_,?_⟩
  · intro x i
    rw [color]
    exact relation M f square s χ (ix i) x
  · rw [FoldMatchedColumns.labelled_gain M f indep c e different,Fintype.card_fin,Fintype.card_coe]
    exact gain

omit [Fintype X] in
/-- The product-count hypothesis involves only the selected independent
columns, which may occupy a small part of the full column set. -/
theorem of_products (M : Matrix X Y K) (f : I→Y) (indep : LinearIndependent K (fun i ↦ M.col (f i)))
    (sign : ∀ i x,M x (f i)=1 ∨ M x (f i)= -1) (s : Finset I) (large : 2≤s.card)
    (H g : ℕ) (cap : (products s (fun i ↦ M.col (f i))).card≤H)
    (budget : 2*H*M.rank≤g*(s.card*(s.card-1))) : RowFold M g := by
  classical
  obtain ⟨χ,hχ,big⟩ := popular s (fun i ↦ M.col (f i)) large H cap
  apply of_fiber M f indep sign s χ hχ g
  have posH : 0<2*H := by
    have pos := card_pos.mpr (show (products s (fun i ↦ M.col (f i))).Nonempty from ⟨χ,hχ⟩)
    omega
  apply Nat.le_of_mul_le_mul_left (c:=2*H) _ posH
  exact budget.trans ((Nat.mul_le_mul_left _ big).trans_eq (by ring))

end LogRank.FoldSelector
