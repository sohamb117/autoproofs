import proofs.LogRank.BlockIndex
import proofs.LogRank.BlockXorGrowth

/-! On a logarithmically easy family, whole-row and whole-column XOR sums
double rapidly at every short scale. -/

namespace LogRank.BlockIndex

open Matrix LogRank.XorCoverProtocol LogRank.UniversalCompletion
open scoped Pointwise

private def flatten (b n : ℕ) : (Fin b → Row (Side n)) ≃+ Row (Input b n) where
  toFun f x := f x.1 x.2
  invFun g i j := g (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem flatten_single (b n : ℕ) (i : Fin b) (s : Side n) :
    flatten b n (Pi.single i (rowBits (@localEntry ℤ _ _ n) s)) =
      rowBits (family ℤ b n) (i,s) := by
  funext ⟨j,t⟩
  by_cases e : i=j
  · subst j
    simp [flatten, rowBits, family]
  · have h := Ne.symm e
    simp [flatten, rowBits, family, e, h, Pi.single_eq_of_ne]

private theorem blocks_eq (b n : ℕ) :
    (blockRows b (rows (@localEntry ℤ _ _ n))).image (flatten b n) = rows (family ℤ b n) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨i,s⟩,hs,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz⟩ := (mem_rows _ _).mp (Finset.mem_product.mp hs).2
    rw [← hz,flatten_single]
    exact (mem_rows _ _).mpr ⟨(i,z),rfl⟩
  · intro ha
    obtain ⟨⟨i,s⟩,rfl⟩ := (mem_rows _ _).mp ha
    exact Finset.mem_image.mpr ⟨_,single_mem_blockRows b _ i ((mem_rows _ _).mpr ⟨s,rfl⟩),
      flatten_single b n i s⟩

/-- Every generator is a padded row of a single index block. -/
noncomputable def orbit (b n t : ℕ) : Finset (Row (Input b n)) :=
  t • insert 0 (rows (family ℤ b n))

private theorem orbit_eq (b n t : ℕ) (hb : 0 < b) :
    orbit b n t = (t • blockRows b (rows (@localEntry ℤ _ _ n))).image (flatten b n) := by
  classical
  have hz : (0 : Row (Input b n)) ∈ rows (family ℤ b n) := by
    rw [← blocks_eq]
    have hs := single_mem_blockRows b _ (⟨0,hb⟩ : Fin b) (zero_local_row n)
    exact Finset.mem_image.mpr ⟨_,hs,by simp⟩
  rw [orbit, Finset.insert_eq_of_mem hz, Finset.image_nsmul, blocks_eq]

theorem orbit_growth (b n e t : ℕ) (hb : 0 < b) (ht : 2*t ≤ b) (he : b*2^e ≤ 2^n) :
    2^(e*t) * (orbit b n t).card ≤ (orbit b n t + orbit b n t).card := by
  classical
  let S := rows (@localEntry ℤ _ _ n)
  let A := blockRows b S
  have hi := (flatten b n).injective
  have cap : b^t * 2^(e*t) ≤ S.card^t := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (he.trans (local_rows_lower n)) t
  have jump := block_doubling_lower b S t ht
  have raw : 2^(e*t) * (t • A).card ≤ ((t • A)+(t • A)).card := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb t)
    calc b^t * (2^(e*t) * (t • A).card) = (b^t * 2^(e*t)) * (t • A).card := by ac_rfl
         _ ≤ S.card^t * (t • A).card := Nat.mul_le_mul_right _ cap
         _ ≤ _ := jump
  rw [orbit_eq b n t hb, ← Finset.image_add, Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ hi]
  exact raw

private theorem double_le_two_pow (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m => rw [pow_succ]; omega

/-- At rank 8n², every scale t between 1 and n has a doubling constant at
least 2^(n*t). Symmetry gives the identical claim for the columns. -/
theorem square_orbit_growth (n t : ℕ) (hn : 0 < n) (ht : t ≤ n) :
    2^(n*t) * (orbit (2*n) (2*n) t).card ≤
      (orbit (2*n) (2*n) t + orbit (2*n) (2*n) t).card := by
  apply orbit_growth <;> try omega
  calc 2*n*2^n ≤ 2^n*2^n := Nat.mul_le_mul_right _ (double_le_two_pow n)
       _ = 2^(2*n) := by rw [two_mul,pow_add]

/-- The numerical bound 12k+t*l+4 from the XOR-sum protocol cannot be
sublinear in n on this family, even after optimizing all its input parameters. -/
theorem sumset_bound_barrier (n t k l : ℕ) (hn : 0 < n) (ht : 0 < t) (hl : 0 < l)
    (hk : (orbit (2*n) (2*n) t + orbit (2*n) (2*n) t).card ≤
      2^k * (orbit (2*n) (2*n) t).card) :
    n ≤ 12*k+l*t+4 := by
  by_cases small : t ≤ n
  · have pos : 0 < (orbit (2*n) (2*n) t).card := by
      apply Finset.card_pos.mpr
      exact Finset.Nonempty.nsmul (Finset.insert_nonempty _ _)
    have e := Nat.le_of_mul_le_mul_right ((square_orbit_growth n t hn small).trans hk) pos
    have nk := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
    have nt := Nat.le_mul_of_pos_right n ht
    omega
  · have big := Nat.le_mul_of_pos_left t hl
    omega

/-- Rectangular parameters give a factor growing with m above the square-root
rank scale. There are 2*2^m blocks, each with 2*(m+1)*2^m local coordinates. -/
theorem rectangular_barrier (m t k l : ℕ) (ht : 0 < t) (hl : m+1 ≤ l)
    (hk : let A := orbit (2*2^m) (2*((m+1)*2^m)) t
          (A+A).card ≤ 2^k * A.card) :
    (m+1)*2^m ≤ 12*k+l*t+4 := by
  let z := 2^m
  let e := (m+1)*z
  let A := orbit (2*z) (2*e) t
  have hz : 0 < z := by dsimp [z]; positivity
  by_cases hs : t ≤ z
  · have hc : 2*z*2^e ≤ 2^(2*e) := by
      have hme : m+1 ≤ e := Nat.le_mul_of_pos_right _ hz
      have hpow : 2*z ≤ 2^e := by
        simpa only [z, pow_succ, Nat.mul_comm] using
          (Nat.pow_le_pow_right (by decide : 0 < 2) hme)
      calc 2*z*2^e ≤ 2^e*2^e := Nat.mul_le_mul_right _ hpow
           _ = 2^(2*e) := by rw [two_mul,pow_add]
    have big : 2^(e*t)*A.card ≤ (A+A).card := orbit_growth (2*z) (2*e) e t (by omega) (by omega) hc
    have pos : 0 < A.card := Finset.card_pos.mpr
      (Finset.Nonempty.nsmul (Finset.insert_nonempty _ _))
    have le := Nat.le_of_mul_le_mul_right (big.trans hk) pos
    have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    have et := Nat.le_mul_of_pos_right e ht
    change e ≤ _
    omega
  · have h := Nat.mul_le_mul hl (Nat.le_of_lt (Nat.lt_of_not_ge hs))
    change (m+1)*z ≤ _
    omega

end LogRank.BlockIndex
