import proofs.LogRank.XorCoverProtocol
import Mathlib.FieldTheory.Finiteness

namespace LogRank.XorCoverProtocol

open scoped Pointwise

/-- Every iterated XOR sum of input rows lies in their binary row space. -/
theorem sumset_card_le_binary_rank {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℤ) (t : ℕ) :
    (t • insert (0 : Row Y) (rows M)).card ≤ 2 ^ (M.map (Int.castRingHom (ZMod 2))).rank := by
  classical
  let D := M.map (Int.castRingHom (ZMod 2))
  let W := Submodule.span (ZMod 2) (Set.range D.row)
  let S := insert (0 : Row Y) (rows M)
  have hs {a : Row Y} (ha : a ∈ S) : a ∈ W := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact W.zero_mem
    · obtain ⟨x,rfl⟩ := (mem_rows M a).mp ha
      exact Submodule.subset_span ⟨x,rfl⟩
  have hsum (n : ℕ) {a : Row Y} (ha : a ∈ n • S) : a ∈ W := by
    induction n generalizing a with
    | zero =>
      have he : a = 0 := by simpa using ha
      exact he ▸ W.zero_mem
    | succ n ih =>
      rw [succ_nsmul] at ha
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp ha
      exact W.add_mem (ih hu) (hs hv)
  let incl : ↥(t • S) → W := fun a ↦ ⟨a.val,hsum t a.property⟩
  have hi : Function.Injective incl := fun _ _ e ↦ Subtype.ext (congrArg (fun w : W ↦ w.val) e)
  calc (t • S).card = Fintype.card ↥(t • S) := (Fintype.card_coe _).symm
       _ ≤ Fintype.card W := Fintype.card_le_of_injective incl hi
       _ = 2 ^ D.rank := by
         rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, D.rank_eq_finrank_span_row]

end LogRank.XorCoverProtocol
