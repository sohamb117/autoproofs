import proofs.LogRank.CovarianceAverage
import proofs.LogRank.CovarianceDescent

/-! A single deterministic protocol from averaged negative covariance
on each high-rank restriction. The local block tables, offsets, row
patterns and moment bounds may all change with the restriction. -/

namespace LogRank.HereditaryCovariance

open Finset Matrix RankCutProtocol UniversalCompletion IntegerVarianceFloor

variable {X Y : Type*} [Fintype X] [Fintype Y]

def Certificate (M : Matrix X Y ℤ) (b t : ℕ) : Prop :=
  ∃ (pat : Fin b→X→Fin t) (H : Fin b→Fin t→Y→ℤ) (offset : Y→ℤ) (B : ℕ),
    (∀ x y,M x y=offset y+∑ i,H i (pat i x) y) ∧
    2*(∑ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤(B:ℤ)*Fintype.card Y ∧
    2*t*(M.map (Int.castRingHom ℝ)).rank*CovarianceCorners.rowErrors (Fintype.card X) B≤Fintype.card X

/-- Average covariance can be tested separately on each restriction.
The final protocol is exact on every input. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (b t : ℕ) (positive : 0<b)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk ℝ M P Q → Certificate (sectionMatrix M P Q) b t) :
    ∃ p : Protocol X Y,p.cost≤8*(Nat.clog 2 (4*t*b)+Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+1)*
      (Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  apply CovarianceDescent.protocol M binary (2*b) t _ _
    (by rw [show 2*t*(2*b)=4*t*b by ring]; exact Nat.le_pow_clog (by decide) _)
    (Nat.le_pow_clog (by decide) _)
  intro P Q hard
  let A := sectionMatrix M P Q
  have nonempty : 0<Fintype.card P := by
    have size := (A.map (Int.castRingHom ℝ)).rank_le_card_height
    change 1<(A.map (Int.castRingHom ℝ)).rank at hard
    omega
  letI : Nonempty P := Fintype.card_pos_iff.mp nonempty
  letI : Nonempty (Fin b) := ⟨⟨0,positive⟩⟩
  obtain ⟨pat,H,offset,B,decomp,average,budget⟩ := localData P Q hard
  obtain ⟨L,S,rows,cols,fixed⟩ := CovarianceAverage.corner A pat H offset
    (fun x y ↦ binary x.val y.val) decomp b t B (Fintype.card_fin b).le (fun _ ↦ (Fintype.card_fin t).le)
    average budget
  exact ⟨L,S,rows,cols,fun y hy x hx z hz ↦ congrArg (Int.castRingHom ℝ) (fixed y hy x hx z hz)⟩

end LogRank.HereditaryCovariance
