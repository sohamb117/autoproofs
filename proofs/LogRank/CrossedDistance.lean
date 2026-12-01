import proofs.LogRank.CubePolynomialDistance
import proofs.LogRank.CrossedCubeProtocol
import proofs.LogRank.CubeSliceCount

/-! For crossed lookup, a single occupied fixed-index fiber already
gives the minimum-distance bound in either orientation. This applies
to the ordinary binary row spans and all signed row-product spans. -/

namespace LogRank.CrossedDistance

open Finset Matrix Submodule CubePolynomialDistance HigherSignMoments
open CrossedCubeMoments CrossedCubeProtocol CubeSliceCount

noncomputable section

private theorem from_fibers {I Y : Type*} [Fintype Y] {n d : ℕ}
    (fiber : I→Word n ↪ Y) (covered : ∀ y,∃ i x,fiber i x=y) (v : Y→ℝ)
    (low : ∀ i,(fun x ↦ v (fiber i x))∈degree n d) (nz : v≠0) :
    2^(n-d) ≤ (support v).card := by
  classical
  obtain ⟨y,hy⟩ := Function.ne_iff.mp nz
  obtain ⟨i,x,rfl⟩ := covered y
  let f := fun z ↦ v (fiber i z)
  have nonzero : f≠0 := fun h ↦ hy (congrFun h x)
  have sub : (support f).map (fiber i) ⊆ support v := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    simpa only [support,mem_filter,mem_univ,true_and,f] using hw
  exact (distance (low i) nonzero).trans (by simpa only [card_map] using card_le_card sub)

private def word_left {n : ℕ} (j : Fin n) : Word n ↪ Word n × Fin n :=
  ⟨fun x ↦ (x,j),fun _ _ eqn ↦ congrArg Prod.fst eqn⟩

private def word_right {n : ℕ} (j : Fin n) : Word n ↪ Fin n × Word n :=
  ⟨fun x ↦ (j,x),fun _ _ eqn ↦ congrArg Prod.snd eqn⟩

/-- Every nonzero signed degree-d row-product codeword in either
orientation occupies at least 2^(n-d) columns of the full table. -/
theorem products (n d : ℕ) :
    (∀ v∈productSpace (crossed (Fin n)) d,v≠0→2^(n-d)≤(support v).card) ∧
    (∀ v∈productSpace (crossed (Fin n)).transpose d,v≠0→2^(n-d)≤(support v).card) :=
  ⟨fun v hv ↦ from_fibers word_left (fun y ↦ ⟨y.2,y.1,rfl⟩) v (crossed_slice hv),
   fun v hv ↦ from_fibers word_right (fun y ↦ ⟨y.1,y.2,rfl⟩) v (crossed_transpose_slice hv)⟩

/-- Real 0/1 matrix of the Boolean crossed-lookup function. -/
def binaryMatrix (n : ℕ) := (bit (Fin n)).map (Int.castRingHom ℝ)

private theorem one_bit {n : ℕ} (i : Fin n) (g : Bool→ℝ) :
    (fun x : Word n ↦ g (x i)) ∈ degree n 1 := by
  simpa using products_mem n 1 (fun _ ↦ i) (fun _ ↦ g)

private theorem binary_slice {n : ℕ} (φ : ℤ→ℝ) (j : Fin n) {v : Word n × Fin n→ℝ}
    (mem : v∈span ℝ (Set.range ((bit (Fin n)).map φ).row)) : (fun x ↦ v (x,j))∈degree n 1 := by
  let ev : (Word n × Fin n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
    { toFun := fun v x ↦ v (x,j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  suffices span ℝ (Set.range ((bit (Fin n)).map φ).row) ≤ (degree n 1).comap ev from this mem
  apply span_le.mpr
  rintro _ ⟨⟨i,w⟩,rfl⟩
  exact one_bit i (fun b ↦ φ (if xor b (w j) then 1 else 0))

private theorem binary_transpose_slice {n : ℕ} (φ : ℤ→ℝ) (j : Fin n) {v : Fin n × Word n→ℝ}
    (mem : v∈span ℝ (Set.range ((bit (Fin n)).map φ).transpose.row)) :
    (fun x ↦ v (j,x))∈degree n 1 := by
  let ev : (Fin n × Word n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
    { toFun := fun v x ↦ v (j,x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  suffices span ℝ (Set.range ((bit (Fin n)).map φ).transpose.row) ≤ (degree n 1).comap ev from this mem
  apply span_le.mpr
  rintro _ ⟨⟨w,i⟩,rfl⟩
  exact one_bit i (fun b ↦ φ (if xor (w j) b then 1 else 0))

private theorem relabeled (n : ℕ) (φ : ℤ→ℝ) :
    (∀ v∈span ℝ (Set.range ((bit (Fin n)).map φ).row),v≠0→2^(n-1)≤(support v).card) ∧
    (∀ v∈span ℝ (Set.range ((bit (Fin n)).map φ).transpose.row),v≠0→2^(n-1)≤(support v).card) :=
  ⟨fun v hv ↦ from_fibers word_left (fun y ↦ ⟨y.2,y.1,rfl⟩) v (fun j ↦ binary_slice φ j hv),
   fun v hv ↦ from_fibers word_right (fun y ↦ ⟨y.1,y.2,rfl⟩) v (fun j ↦ binary_transpose_slice φ j hv)⟩

/-- The ordinary real row and column codes of crossed binary lookup
have minimum support at least half of a full n-bit cube. -/
theorem ordinary (n : ℕ) :
    (∀ v∈span ℝ (Set.range (binaryMatrix n).row),v≠0→2^(n-1)≤(support v).card) ∧
    (∀ v∈span ℝ (Set.range (binaryMatrix n).transpose.row),v≠0→2^(n-1)≤(support v).card) :=
  relabeled n (Int.castRingHom ℝ)

def complementBit (n : ℕ) : Matrix (Fin n × Word n) (Word n × Fin n) ℤ :=
  fun x y ↦ 1-bit (Fin n) x y

/-- Describing the zero entries instead of the one entries gives the
same lower bound for both ordinary spans. -/
theorem complement (n : ℕ) :
    let A := (complementBit n).map (Int.castRingHom ℝ)
    (∀ v∈span ℝ (Set.range A.row),v≠0→2^(n-1)≤(support v).card) ∧
    (∀ v∈span ℝ (Set.range A.transpose.row),v≠0→2^(n-1)≤(support v).card) :=
  relabeled n (fun z ↦ (Int.castRingHom ℝ) (1-z))

/-- Complementing every bit of Alice's word swaps the two outputs.
Consequently both binary indicator matrices have identical real rank. -/
theorem complement_rank (n : ℕ) : ((complementBit n).map (Int.castRingHom ℝ)).rank=(binaryMatrix n).rank := by
  let flip (x : Fin n × Word n) := (x.1,fun i ↦ !(x.2 i))
  have invol : Function.Involutive flip := by
    rintro ⟨i,w⟩
    simp [flip]
  let e := invol.toPerm flip
  have equal : (complementBit n).map (Int.castRingHom ℝ) =
      (binaryMatrix n).submatrix e (Equiv.refl _) := by
    ext x y
    change (Int.castRingHom ℝ) (1-(if xor (y.1 x.1) (x.2 y.2) then 1 else 0)) =
      (Int.castRingHom ℝ) (if xor (y.1 x.1) (!(x.2 y.2)) then 1 else 0)
    cases y.1 x.1 <;> cases x.2 y.2 <;> norm_num
  rw [equal,Matrix.rank_submatrix]

end
end LogRank.CrossedDistance
