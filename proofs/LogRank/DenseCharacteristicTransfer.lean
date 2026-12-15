import proofs.LogRank.DensePrimeDescent
import Mathlib.Data.Nat.Prime.Infinite

/-! A rank-drop witness for an integer matrix over any field transfers to
a prime field. In characteristic zero, the witnessing prime can be chosen
larger than the absolute determinant of a maximal nonzero minor. -/

namespace LogRank.DenseCharacteristicTransfer

open Matrix RankCutProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem rank_of_minor {r : ℕ} (A : Matrix X Y ℤ) (K : Type*) [Field K]
    (x : Fin r → X) (y : Fin r → Y) (nz : (((A.submatrix x y).det : ℤ) : K) ≠ 0) :
    r ≤ (A.map (Int.castRingHom K)).rank := by
  classical
  let D := (A.submatrix x y).map (Int.castRingHom K)
  have det : D.det ≠ 0 := by simpa only [Int.cast_det] using nz
  have full := Matrix.rank_of_isUnit D (D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr det))
  have incl := IntegerRankReduction.submatrix_le (A.map (Int.castRingHom K)) x y
  change D.rank ≤ _ at incl
  simpa only [full,Fintype.card_fin] using incl

private theorem cast_rank_le (A : Matrix X Y ℤ) (K L : Type*) [Field K] [Field L]
    (transfer : ∀ z : ℤ, (z : K)≠0 → (z : L)≠0) :
    (A.map (Int.castRingHom K)).rank ≤ (A.map (Int.castRingHom L)).rank := by
  obtain ⟨x,y,det⟩ := IntegerRankReduction.full_minor (A.map (Int.castRingHom K))
  apply rank_of_minor A L x y (transfer _ _)
  simpa only [Int.cast_det] using det

/-- Integer-matrix ranks depend only on the characteristic of the field. -/
theorem rank_eq_of_char (A : Matrix X Y ℤ) (K L : Type*) [Field K] [Field L]
    (p : ℕ) [CharP K p] [CharP L p] :
    (A.map (Int.castRingHom K)).rank = (A.map (Int.castRingHom L)).rank := by
  have cast (z : ℤ) : (z : K)=0 ↔ (z : L)=0 :=
    (CharP.intCast_eq_zero_iff K p z).trans (CharP.intCast_eq_zero_iff L p z).symm
  exact Nat.le_antisymm (cast_rank_le A K L (fun z ↦ (cast z).not.mp))
    (cast_rank_le A L K (fun z ↦ (cast z).not.mpr))

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Some prime attains the full characteristic-zero rank. -/
theorem attaining_prime (A : Matrix X Y ℤ) (K : Type*) [Field K] [CharZero K] :
    ∃ p : Nat.Primes,(A.map (Int.castRingHom (ZMod p.val))).rank=(A.map (Int.castRingHom K)).rank := by
  obtain ⟨x,y,det⟩ := IntegerRankReduction.full_minor (A.map (Int.castRingHom K))
  let z := (A.submatrix x y).det
  have nz : (z : K) ≠ 0 := by simpa only [z,Int.cast_det] using det
  have nz' : z ≠ 0 := fun h ↦ nz (by simp [h])
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (z.natAbs+1)
  let pi : Nat.Primes := ⟨p,prime⟩
  letI : Fact pi.val.Prime := ⟨pi.property⟩
  refine ⟨pi,Nat.le_antisymm (IntegerRankReduction.cast_rank_le A (ZMod pi.val) K) (rank_of_minor A (ZMod pi.val) x y ?_)⟩
  intro equal
  have divides := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp equal
  have small : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr nz')
    (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr divides)
  omega

/-- For a parent and a candidate corner, one prime agrees on the parent and
bounds the candidate from above. The matrices need not be related. -/
theorem witness {U V : Type*} [Fintype U] [Fintype V] (A : Matrix X Y ℤ) (D : Matrix U V ℤ)
    (K : Type*) [Field K] : ∃ p : Nat.Primes,
    (A.map (Int.castRingHom (ZMod p.val))).rank=(A.map (Int.castRingHom K)).rank ∧
    (D.map (Int.castRingHom (ZMod p.val))).rank≤(D.map (Int.castRingHom K)).rank := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with prime|zero
  · let p : Nat.Primes := ⟨ringChar K,prime⟩
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact ⟨p,rank_eq_of_char A (ZMod p.val) K p.val,(rank_eq_of_char D (ZMod p.val) K p.val).le⟩
  · letI : CharZero K := (CharP.charP_zero_iff_charZero K).mp (ringChar.of_eq zero)
    obtain ⟨p,matchRank⟩ := attaining_prime A K
    exact ⟨p,matchRank,IntegerRankReduction.cast_rank_le D (ZMod p.val) K⟩

variable {I : Type*} (F : I → Type*) [∀ i,Field (F i)]

omit [Fintype X] [Fintype Y] in
/-- The catalogue of possible witness fields need not be finite. -/
theorem corners (M : Matrix X Y ℤ) (f q w : ℕ) (hit : DenseFieldCorners.Corners F M f q w) :
    DensePrimeProtocol.Corners M f q w := by
  intro P Q hard
  let A := sectionMatrix M P Q
  have low (i : I) : w < rk (F i) M P Q := by
    obtain ⟨p,matchRank,_⟩ := witness A A (F i)
    exact (hard p).trans_eq matchRank
  obtain ⟨L,hL,S,hS,vol,i,drop⟩ := hit P Q low
  obtain ⟨p,matchRank,bound⟩ := witness A (sectionMatrix M L S) (F i)
  change DensePrimeProtocol.primeRank p M P Q=rk (F i) M P Q at matchRank
  change DensePrimeProtocol.primeRank p M L S≤rk (F i) M L S at bound
  exact ⟨L,hL,S,hS,vol,p,(Nat.mul_le_mul_left q bound).trans
    (drop.trans_eq (congrArg (fun r ↦ (q-1)*r) matchRank.symm))⟩

end LogRank.DenseCharacteristicTransfer
