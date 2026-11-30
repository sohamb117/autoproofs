import proofs.LogRank.TwoStepLookup

/-! Distinct binary profiles provide a factorization of exactly that width. -/

namespace LogRank.XorCoverProtocol

open Matrix

theorem rank_le_profiles {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Type*) [Field K] (M : Matrix X Y ℤ) (hM : ∀ x y, M x y = 0 ∨ M x y = 1) :
    (M.map (Int.castRingHom K)).rank ≤ (rows M).card := by
  classical
  let L : Matrix X (rows M) K := fun x p ↦ if rowBits M x = p.val then 1 else 0
  let R : Matrix (rows M) Y K := fun p y ↦ CodedLookup.readBit K (p.val y)
  have factor : M.map (Int.castRingHom K) = L*R := by
    ext x y
    let p : rows M := ⟨rowBits M x,(mem_rows M _).mpr ⟨x,rfl⟩⟩
    have rwf (q : rows M) : L x q = if p=q then 1 else 0 := by
      simp [L,p,Subtype.ext_iff]
    rw [Matrix.mul_apply]
    simp only [rwf,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rcases hM x y with h|h <;> simp [R,p,CodedLookup.readBit,rowBits,h]
  rw [factor]
  exact (Matrix.rank_mul_le_right L R).trans ((Matrix.rank_le_card_height R).trans_eq (Fintype.card_coe _))

end LogRank.XorCoverProtocol
