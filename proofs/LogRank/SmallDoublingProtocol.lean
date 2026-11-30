import proofs.LogRank.XorCoverProtocol
import PFR.ImprovedPFR

/-! A deterministic protocol of cost O(log rank + log K) when the distinct
rows of a Boolean matrix have XOR doubling constant K. The PFR dependency
is teorth/pfr at v4.19.0 (859f6b23d5532de385cff18fc25381e715dba199). -/

namespace LogRank.XorCoverProtocol

open Matrix LogRank.UniversalCompletion
open scoped Pointwise

/-- All inputs, including matrices with repeated rows and columns or an empty
input set, are covered. The parameters k and l bound the binary logarithms of
the row doubling constant and real rank plus one, respectively. -/
theorem small_doubling_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (k l : ℕ)
    (hk : (rows M + rows M).card ≤ 2^k * (rows M).card)
    (hl : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : Protocol X Y, p.cost ≤ 12*k+l+4 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨.leaf 0, Nat.zero_le _, fun x ↦ isEmptyElim x⟩
  | inr he =>
    let A : Set (Row Y) := rows M
    have ane : A.Nonempty := ⟨_, (mem_rows M _).mpr ⟨Classical.choice he,rfl⟩⟩
    have ac : Nat.card A = (rows M).card := by simp [A, Nat.card_eq_fintype_card]
    have dac : Nat.card (A+A) = (rows M + rows M).card := by
      change Nat.card ((↑(rows M) : Set (Row Y)) + (↑(rows M) : Set (Row Y))) = _
      rw [← Finset.coe_add]
      rw [Set.Nat.card_coe_set_eq, Set.ncard_coe_Finset]
    have ah : (Nat.card (A+A) : ℝ) ≤ (2:ℝ)^k * Nat.card A := by
      rw [ac,dac]
      exact_mod_cast hk
    obtain ⟨H,c,hc,_,_,cover⟩ := PFR_conjecture_improv_aux ane ah
    let C := c.toFinset
    have cc : C.card = Nat.card c := by simp [C, Nat.card_eq_fintype_card]
    have hH : (0:ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
    have cH : C.card^2 * Fintype.card H.toAddSubgroup ≤ 2^(12*k) * (rows M).card := by
      rw [cc, ← ac]
      change Nat.card c ^ 2 * Fintype.card H ≤ _
      rw [← Nat.card_eq_fintype_card]
      have sqrtH := Real.sqrt_pos_of_pos hH
      rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hH.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hc
      have hmul := (le_div_iff₀ sqrtH).mp hc
      have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.card c : ℝ) * Real.sqrt (Nat.card H)) hmul 2
      rw [mul_pow, Real.sq_sqrt hH.le, mul_pow, Real.sq_sqrt (by positivity)] at sq
      have ex : (((2:ℝ)^k)^(6:ℝ))^2 = (2:ℝ)^(12*k) := by
        rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, ← pow_mul]
        congr 1
        omega
      rw [ex] at sq
      exact_mod_cast sq
    have sub (a : rows M) : ∃ z : C, a.val - z.val ∈ H.toAddSubgroup := by
      obtain ⟨z,hz,h,hh,es⟩ := cover a.property
      refine ⟨⟨z, by simpa [C] using hz⟩, ?_⟩
      change a.val-z ∈ H
      rw [← es, add_sub_cancel_left]
      exact hh
    apply weighted_coset_protocol M hM C H.toAddSubgroup sub (12*k+l)
    calc C.card^2 * Fintype.card H.toAddSubgroup * ((M.map (Int.castRingHom ℝ)).rank+1)
          ≤ (2^(12*k) * (rows M).card) * 2^l := Nat.mul_le_mul cH hl
         _ = (rows M).card * 2^(12*k+l) := by rw [pow_add]; ac_rfl

/-- Either party can supply the small-doubling row set, by transposing the protocol. -/
theorem either_side_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (k l : ℕ)
    (hk : (rows M + rows M).card ≤ 2^k * (rows M).card ∨
      (rows M.transpose + rows M.transpose).card ≤ 2^k * (rows M.transpose).card)
    (hl : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : Protocol X Y, p.cost ≤ 12*k+l+4 ∧ ∀ x y, p.eval x y = M x y := by
  rcases hk with hr|hc
  · exact small_doubling_protocol M hM k l hr hl
  · have ht : (M.transpose.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l := by
      change (M.map (Int.castRingHom ℝ)).transpose.rank+1 ≤ 2^l
      simpa using hl
    obtain ⟨p,hp,ep⟩ := small_doubling_protocol M.transpose (fun y x ↦ hM x y) k l hc ht
    exact ⟨ResidueProtocol.swap p, by simpa [ResidueProtocol.swap_cost] using hp,
      fun x y ↦ (ResidueProtocol.swap_eval p y x).trans (ep y x)⟩

end LogRank.XorCoverProtocol
