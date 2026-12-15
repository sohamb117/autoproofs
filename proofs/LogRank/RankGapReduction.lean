import proofs.LogRank.FieldRankGadgets
import proofs.LogRank.ModThreeIntersection
import Mathlib.Algebra.Field.ZMod

/-! Restricting a Boolean input to have ternary rank at most any fixed positive
power of its real rank still retains the unrestricted log-rank problem. -/

namespace LogRank.RankGapReduction

open Matrix LogRank.FieldIndependent LogRank.UniversalCompletion
open LogRank.ModThreeIntersection

def scale (t k : ℕ) : ℕ := t + 5*k + 5

def bits (t k : ℕ) : ℕ := 5*k * ((scale t k).log2 + 1)

theorem quantitative_padding (t k : ℕ) :
    (t + 1 + (bits t k + 1)^2)^k ≤ 2^(bits t k) ∧
      2^(bits t k) ≤ (2*scale t k)^(5*k) := by
  let b := scale t k
  let n := bits t k
  have hb : 2 ≤ b := by simp [b, scale]
  have hb0 : b ≠ 0 := by omega
  have hn : n+1 ≤ b^2 := by
    have h₁ := Nat.mul_le_mul_left (5*k) (Nat.add_le_add_right (Nat.log2_le_self b) 1)
    have h₂ : 5*k ≤ b-1 := by simp [b, scale]; omega
    have h₃ := Nat.mul_le_mul_right (b+1) h₂
    have eb : b-1+1=b := by omega
    change 5*k*(b.log2+1)+1 ≤ _
    nlinarith
  have ht : t+1 ≤ b := by dsimp [b, scale]; omega
  have h4 : b ≤ b^4 := Nat.le_pow (by decide)
  have hn2 : (n+1)^2 ≤ b^4 := by simpa [← pow_mul] using Nat.pow_le_pow_left hn 2
  have hbase : t+1+(n+1)^2 ≤ b^5 := by
    calc
      _ ≤ b^4 + b^4 := Nat.add_le_add (ht.trans h4) hn2
      _ = 2*b^4 := by ring
      _ ≤ b*b^4 := Nat.mul_le_mul_right _ hb
      _ = _ := by ring
  have hlow : b ≤ 2^(b.log2+1) := Nat.lt_log2_self.le
  have hhigh : 2^(b.log2+1) ≤ 2*b := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hb0)
  constructor
  · change (t+1+(n+1)^2)^k ≤ 2^(5*k*(b.log2+1))
    calc
      _ ≤ (b^5)^k := Nat.pow_le_pow_left hbase k
      _ = b^(5*k) := (pow_mul b 5 k).symm
      _ ≤ (2^(b.log2+1))^(5*k) := Nat.pow_le_pow_left hlow _
      _ = _ := by rw [← pow_mul, Nat.mul_comm (b.log2+1)]
  · change 2^(5*k*(b.log2+1)) ≤ (2*b)^(5*k)
    rw [Nat.mul_comm (5*k), pow_mul]
    exact Nat.pow_le_pow_left hhigh _

/-- Attach the residue matrix as a disconnected block. -/
def attach {X Y : Type*} (M : Matrix X Y ℤ) (n : ℕ) :
    Matrix (X ⊕ (Word n × Fin 3)) (Y ⊕ Word n) ℤ :=
  fromBlocks M 0 0 (hits ℤ n)

theorem attach_binary {X Y : Type*} {M : Matrix X Y ℤ} (hM : Binary M) (n : ℕ) :
    Binary (attach M n) := by
  rintro (i|i) (j|j) <;> simp [attach] <;> first | exact hM _ _ | exact binary_hits _ _ _

theorem attach_rank {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (n : ℕ) (F : Type*) [Field F] :
    ((attach M n).map (Int.castRingHom F)).rank = (M.map (Int.castRingHom F)).rank + (hits F n).rank := by
  have e : (attach M n).map (Int.castRingHom F) =
      fromBlocks (M.map (Int.castRingHom F)) 0 0 (hits F n) := by
    ext (i|i) (j|j) <;> simp [attach, hits, Matrix.map_apply]
  rw [e, FieldRankGadgets.rank_block_sum]

universe w
/-- The original matrix occurs literally as a submatrix and can be computed by
restricting any protocol for the enlarged matrix. -/
theorem universal_power_gap {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : Type*) [Field K] [CharZero K] (M : Matrix X Y ℤ) (hM : Binary M) (k : ℕ) :
    let r := (M.map (Int.castRingHom K)).rank
    ∃ s : Finset Y,
      let t := 2*s.card
      let n := bits t k
      ∃ N : Matrix (((s ⊕ s) ⊕ X) ⊕ (Word n × Fin 3)) (((s ⊕ s) ⊕ Y) ⊕ Word n) ℤ,
        Binary N ∧ (∃ f g, N.submatrix f g = M) ∧ t ≤ 4*r*((r+7).log2+1) ∧
        let R := t + 2^n
        R ≤ t + (2 * scale t k)^(5*k) ∧
        (N.map (Int.castRingHom (ZMod 3))).rank^k ≤ R ∧
        ∀ (F : Type w) [Field F], (3:F) ≠ 0 → (N.map (Int.castRingHom F)).rank = R := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨s, hs, P, Q, hP, hQ, hf⟩ := LogRank.SignedDecomposition.signed_factorization K M hM
  let C := M.submatrix id (fun j : s ↦ j.val)
  let A := completion C P Q M
  have hA : Binary A := binary_completion (fun i j ↦ hM i j) hP hQ hM
  have hsub : A.submatrix Sum.inr Sum.inr = M := original_block C P Q M
  have hsize : 2*s.card ≤ 4*(M.map (Int.castRingHom K)).rank*
      (((M.map (Int.castRingHom K)).rank+7).log2+1) := by
    have e := LogRank.SignedDecomposition.near_linear_size hs
    nlinarith
  let t := 2*s.card
  have hthree : (A.map (Int.castRingHom (ZMod 3))).rank = t := by
    simpa [t, A] using rank_every_field (ZMod 3) C P Q M hf
  have hfields (F : Type w) [Field F] : (A.map (Int.castRingHom F)).rank = t := by
    simpa [t, A] using rank_every_field F C P Q M hf
  let n := bits t k
  have e := quantitative_padding t k
  refine ⟨s, attach A n, attach_binary hA n, ⟨Sum.inl ∘ Sum.inr, Sum.inl ∘ Sum.inr, hsub⟩,
    hsize, Nat.add_le_add_left e.2 t, ?_, ?_⟩
  · change ((attach A n).map (Int.castRingHom (ZMod 3))).rank ^ k ≤ t + 2^n
    rw [attach_rank A n (ZMod 3), hthree]
    have h := Nat.add_le_add_left (ternary_rank_upper n) t
    have h' : t + (hits (ZMod 3) n).rank ≤ t + 1 + (n+1)^2 := by simpa [Nat.add_assoc] using h
    exact ((Nat.pow_le_pow_left h' k).trans e.1).trans (Nat.le_add_left _ _)
  · intro F _ hF
    rw [attach_rank, hfields, full_rank hF]

end LogRank.RankGapReduction
