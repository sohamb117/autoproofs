import proofs.LogRank.XorSumsetDimension
import proofs.LogRank.XorSumsetRank
import PFR.ImprovedPFR

/-! A deterministic protocol of cost O(log rank + log K) when the distinct
rows of a Boolean matrix have XOR doubling constant K. The PFR dependency
is teorth/pfr at v4.19.0 (859f6b23d5532de385cff18fc25381e715dba199). -/

namespace LogRank.XorCoverProtocol

open Matrix LogRank.UniversalCompletion
open scoped Pointwise

/-- Enlarge the row family while controlling the dimension of its signed row space. -/
theorem small_doubling_in_superset {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (E : Finset (Row Y)) (inc : rows M ⊆ E)
    (W : Submodule ℝ (Y → ℝ)) (hw : ∀ a : E, signs a.val ∈ W) (k l : ℕ)
    (hk : (E+E).card ≤ 2^k * E.card) (hl : Module.finrank ℝ W ≤ 2^l) :
    ∃ p : Protocol X Y, p.cost ≤ 12*k+l+4 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨.leaf 0, Nat.zero_le _, fun x ↦ isEmptyElim x⟩
  | inr he =>
    let A : Set (Row Y) := E
    have ane : A.Nonempty := ⟨_, inc ((mem_rows M _).mpr ⟨Classical.choice he,rfl⟩)⟩
    have ac : Nat.card A = E.card := by simp [A, Nat.card_eq_fintype_card]
    have dac : Nat.card (A+A) = (E+E).card := by
      change Nat.card ((↑E : Set (Row Y)) + (↑E : Set (Row Y))) = _
      rw [← Finset.coe_add]
      rw [Set.Nat.card_coe_set_eq, Set.ncard_coe_Finset]
    have ah : (Nat.card (A+A) : ℝ) ≤ (2:ℝ)^k * Nat.card A := by
      rw [ac,dac]
      exact_mod_cast hk
    obtain ⟨H,c,hc,_,_,cover⟩ := PFR_conjecture_improv_aux ane ah
    let C := c.toFinset
    have cc : C.card = Nat.card c := by simp [C, Nat.card_eq_fintype_card]
    have hH : (0:ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
    have cH : C.card^2 * Fintype.card H.toAddSubgroup ≤ 2^(12*k) * E.card := by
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
    have sub (a : E) : ∃ z : C, a.val - z.val ∈ H.toAddSubgroup := by
      obtain ⟨z,hz,h,hh,es⟩ := cover a.property
      refine ⟨⟨z, by simpa [C] using hz⟩, ?_⟩
      change a.val-z ∈ H
      rw [← es, add_sub_cancel_left]
      exact hh
    apply cover_protocol_with_space M hM E C inc H.toAddSubgroup sub W hw (12*k+l)
    calc C.card^2 * Fintype.card H.toAddSubgroup * Module.finrank ℝ W
          ≤ (2^(12*k) * E.card) * 2^l := Nat.mul_le_mul cH hl
         _ = E.card * 2^(12*k+l) := by rw [pow_add]; ac_rfl

/-- All inputs, including matrices with repeated rows and columns or an empty
input set, are covered. The parameters k and l bound the binary logarithms of
the row doubling constant and real rank plus one, respectively. -/
theorem small_doubling_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (k l : ℕ)
    (hk : (rows M + rows M).card ≤ 2^k * (rows M).card)
    (hl : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : Protocol X Y, p.cost ≤ 12*k+l+4 ∧ ∀ x y, p.eval x y = M x y := by
  obtain ⟨W,_,hw,hd⟩ := signed_row_space M hM
  exact small_doubling_in_superset M hM (rows M) (fun _ ha ↦ ha) W hw k l hk (hd.trans hl)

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

/-- All XOR sums of at most t rows, obtained by padding with zero. -/
noncomputable def rowSums {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ) (t : ℕ) :
    Finset (Row Y) := t • insert 0 (rows M)

/-- It suffices for the t-fold row sumset to have small doubling. The protocol
does not require small doubling of the original rows. -/
theorem sumset_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (t k l : ℕ) (ht : t ≠ 0)
    (hk : (rowSums M t + rowSums M t).card ≤ 2^k * (rowSums M t).card)
    (hl : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : Protocol X Y, p.cost ≤ 12*k+l*t+4 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  let S := insert (0 : Row Y) (rows M)
  have iz : (0 : Row Y) ∈ S := Finset.mem_insert_self _ _
  have inc : rows M ⊆ rowSums M t := fun _ ha ↦
    Finset.subset_nsmul iz ht (Finset.mem_insert_of_mem ha)
  obtain ⟨W,h1,hw,hr⟩ := signed_row_space M hM
  have allS (a : Row Y) (ha : a ∈ S) : signs a ∈ W := by
    rcases Finset.mem_insert.mp ha with rfl|hm
    · have e : signs (0 : Row Y) = 1 := by ext y; simp [signs, phase]
      exact e ▸ h1
    · exact hw ⟨a,hm⟩
  have dim : Module.finrank ℝ ↥(W^t : Submodule ℝ (Y → ℝ)) ≤ 2^(l*t) := by
    rw [pow_mul]
    exact (finrank_pow_le W t).trans (Nat.pow_le_pow_left (hr.trans hl) t)
  exact small_doubling_in_superset M hM (rowSums M t) inc (W^t)
    (fun a ↦ signs_mem_pow S W allS t a.property) k (l*t) hk dim

private theorem doubling_scale (f : ℕ → ℕ) (m k q : ℕ) (h0 : 0 < f 0)
    (hm : f (m+1) ≤ 2^q) (hq : q ≤ (m+1)*k) :
    ∃ j ≤ m, f (j+1) ≤ 2^k * f j := by
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ m) : 2^(i*k) ≤ f i := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      calc 2^((i+1)*k) = 2^k * 2^(i*k) := by rw [Nat.succ_mul, pow_add, Nat.mul_comm]
           _ ≤ 2^k * f i := Nat.mul_le_mul_left _ (ih (by omega))
           _ ≤ f (i+1) := (h i (by omega)).le
  have last : 2^((m+1)*k) < f (m+1) := by
    calc 2^((m+1)*k) = 2^k * 2^(m*k) := by rw [Nat.succ_mul, pow_add, Nat.mul_comm]
         _ ≤ 2^k * f m := Nat.mul_le_mul_left _ (grow m le_rfl)
         _ < f (m+1) := h m le_rfl
  exact (not_lt_of_ge (hm.trans (Nat.pow_le_pow_right (by decide) hq))) last

/-- For any finite Boolean matrix this trades off the binary rank and the
logarithm of the real rank. A low-growth dyadic scale exists because every XOR
sum of rows stays inside the binary row space. -/
theorem mixed_rank_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (m k l : ℕ)
    (hq : (M.map (Int.castRingHom Bit)).rank ≤ (m+1)*k)
    (hl : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : Protocol X Y, p.cost ≤ 12*k+l*2^m+4 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  let f (i : ℕ) := (rowSums M (2^i)).card
  have h0 : 0 < f 0 := by
    simp [f, rowSums, Finset.card_pos]
  have lim : f (m+1) ≤ 2^(M.map (Int.castRingHom Bit)).rank :=
    sumset_card_le_binary_rank M (2^(m+1))
  obtain ⟨j,hj,small⟩ := doubling_scale f m k _ h0 lim hq
  have eqn : rowSums M (2^(j+1)) = rowSums M (2^j) + rowSums M (2^j) := by
    simp only [rowSums, pow_succ, Nat.mul_two, add_nsmul]
  have hk : (rowSums M (2^j) + rowSums M (2^j)).card ≤ 2^k * (rowSums M (2^j)).card := by
    simpa only [f, eqn] using small
  obtain ⟨p,hp,ep⟩ := sumset_protocol M hM (2^j) k l (by positivity) hk hl
  exact ⟨p,hp.trans (by gcongr; decide),ep⟩

/-- A sublinear binary-rank bound in elementary integer parameters whenever
the logarithm of the real rank is sufficiently smaller than the binary rank. -/
theorem rank_ratio_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (m l : ℕ)
    (hl : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l)
    (hscale : l*4^m ≤ (M.map (Int.castRingHom Bit)).rank) :
    let q := (M.map (Int.castRingHom Bit)).rank
    ∃ p : Protocol X Y, p.cost ≤ 13*(q/(m+1)+1)+4 ∧ ∀ x y, p.eval x y = M x y := by
  let q := (M.map (Int.castRingHom Bit)).rank
  have qcap : q ≤ (m+1)*(q/(m+1)+1) := (Nat.lt_mul_div_succ q (Nat.succ_pos m)).le
  have lc : l*2^m ≤ q/(m+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos m)).2
    calc l*2^m*(m+1) ≤ l*2^m*2^m := Nat.mul_le_mul_left _ (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
         _ = l*4^m := by rw [mul_assoc, ← mul_pow]; norm_num
         _ ≤ q := hscale
  obtain ⟨p,hp,ep⟩ := mixed_rank_protocol M hM m (q/(m+1)+1) l qcap hl
  refine ⟨p, ?_, ep⟩
  change p.cost ≤ 13*(q/(m+1)+1)+4
  omega

end LogRank.XorCoverProtocol
