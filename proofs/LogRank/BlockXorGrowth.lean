import proofs.LogRank.XorCoverProtocol

/-! Growth of repeated sums of profiles supported in individual blocks. -/

namespace LogRank.XorCoverProtocol

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- One input from S, placed in one of b labelled blocks. -/
def blockRows (b : ℕ) (S : Finset V) : Finset (Fin b → V) :=
  (Finset.univ ×ˢ S).image (fun p : Fin b × V ↦ Pi.single p.1 p.2)

theorem single_mem_blockRows (b : ℕ) (S : Finset V) (i : Fin b) {v : V} (hv : v ∈ S) :
    Pi.single i v ∈ blockRows b S := by
  exact Finset.mem_image.mpr ⟨(i,v), Finset.mem_product.mpr ⟨Finset.mem_univ i,hv⟩,rfl⟩

/-- A sum of t blocks can be specified by t block labels and t elements of S. -/
theorem block_card_upper (b : ℕ) (S : Finset V) (t : ℕ) :
    (t • blockRows b S).card ≤ (b * S.card)^t := by
  have h : (blockRows b S).card ≤ b * S.card := by
    apply Finset.card_image_le.trans
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, le_refl]
  exact Finset.card_nsmul_le.trans (Nat.pow_le_pow_left h t)

private theorem sum_in_nsmul {U : Type*} [AddCommMonoid U] [DecidableEq U]
    (S : Finset U) (n : ℕ) (f : Fin n → U) (hf : ∀ i, f i ∈ S) :
    ∑ i, f i ∈ n • S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, succ_nsmul']
    exact Finset.add_mem_add (hf 0) (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ))

/-- Place any ordered d-tuple of S in the first d coordinates. Reading those
coordinates recovers the tuple, so all these sums are distinct. -/
theorem block_card_lower (b : ℕ) (S : Finset V) (d : ℕ) (hd : d ≤ b) :
    S.card^d ≤ (d • blockRows b S).card := by
  classical
  let encode (x : Fin d → S) : Fin b → V := ∑ i, Pi.single (Fin.castLE hd i) (x i).val
  have get (x : Fin d → S) (i : Fin d) : encode x (Fin.castLE hd i) = (x i).val := by
    simp [encode, Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective encode := by
    intro x y h
    funext i
    apply Subtype.ext
    rw [← get x i, ← get y i, h]
  have mem (x : Fin d → S) : encode x ∈ d • blockRows b S :=
    sum_in_nsmul _ _ _ (fun i ↦ single_mem_blockRows b S _ (x i).property)
  let embed (x : Fin d → S) : ↥(d • blockRows b S) := ⟨encode x, mem x⟩
  have hi : Function.Injective embed := fun x y e ↦ inj (congrArg Subtype.val e)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective embed hi

/-- Up through scale b/2, the doubling ratio of t • A is at least
(|S|/b)^t whenever the denominator is positive. -/
theorem block_doubling_lower (b : ℕ) (S : Finset V) (t : ℕ) (ht : 2*t ≤ b) :
    let A := blockRows b S
    S.card^t * (t • A).card ≤ b^t * ((t • A) + (t • A)).card := by
  dsimp only
  calc S.card^t * (t • blockRows b S).card ≤ S.card^t * (b*S.card)^t :=
         Nat.mul_le_mul_left _ (block_card_upper b S t)
       _ = b^t * S.card^(2*t) := by rw [two_mul, pow_add, mul_pow]; exact Nat.mul_left_comm _ _ _
       _ ≤ b^t * ((2*t) • blockRows b S).card := Nat.mul_le_mul_left _ (block_card_lower b S _ ht)
       _ = _ := by rw [two_mul, add_nsmul]

end LogRank.XorCoverProtocol
