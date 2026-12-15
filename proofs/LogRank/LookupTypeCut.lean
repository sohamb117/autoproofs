import proofs.LogRank.CodedLookup

/-! After Alice announces her input type, one side of each remaining lookup
matrix has few distinct profiles and hence small XOR doubling. -/

namespace LogRank.CodedLookup

open Matrix LogRank.XorCoverProtocol
open scoped Pointwise

variable {I Q : Type*}

def wordBranch (w : I → Row Q) : Matrix I (I ⊕ Q) ℤ :=
  (table ℤ w).submatrix Sum.inl id

def coordinateBranch (w : I → Row Q) : Matrix Q (I ⊕ Q) ℤ :=
  (table ℤ w).submatrix Sum.inr id

/-- On word rows, every word column is zero and there are only |Q| remaining
columns. On coordinate rows, Alice has only |Q| possible inputs. -/
theorem type_cut_profiles [Fintype I] [Fintype Q] (w : I → Row Q) :
    (rows (wordBranch w).transpose).card ≤ Fintype.card Q+1 ∧
    (rows (coordinateBranch w)).card ≤ Fintype.card Q := by
  classical
  let M := (wordBranch w).transpose
  let f (q : Q) := rowBits M (.inr q)
  have inc : rows M ⊆ insert (0 : Row I) (Finset.univ.image f) := by
    intro a ha
    obtain ⟨i,rfl⟩ := (mem_rows M a).mp ha
    cases i with
    | inl i =>
      have hz : rowBits M (.inl i) = 0 := by
        funext j
        change ((0 : ℤ) : Bit) = 0
        simp
      rw [hz]
      exact Finset.mem_insert_self _ _
    | inr q =>
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ q))
  have hf : (Finset.univ.image f).card ≤ Fintype.card Q := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := f))
  refine ⟨(Finset.card_le_card inc).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right hf 1)), ?_⟩
  let g (q : Q) : rows (coordinateBranch w) :=
    ⟨rowBits (coordinateBranch w) q, (mem_rows _ _).mpr ⟨q,rfl⟩⟩
  have onto : Function.Surjective g := by
    intro a
    obtain ⟨q,hq⟩ := (mem_rows _ _).mp a.property
    exact ⟨q,Subtype.ext hq⟩
  simpa using Fintype.card_le_of_surjective g onto

/-- The first branch has small column doubling and the second has small row
doubling, uniformly over the code and the number of words. -/
theorem type_cut_doubling [Fintype I] [Fintype Q] (w : I → Row Q) :
    let B := rows (wordBranch w).transpose
    let A := rows (coordinateBranch w)
    (B+B).card ≤ (Fintype.card Q+1)*B.card ∧
      (A+A).card ≤ Fintype.card Q*A.card := by
  obtain ⟨hw,hq⟩ := type_cut_profiles w
  exact ⟨Finset.card_add_le.trans (Nat.mul_le_mul_right _ hw),
    Finset.card_add_le.trans (Nat.mul_le_mul_right _ hq)⟩

end LogRank.CodedLookup
