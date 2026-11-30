import proofs.LogRank.SymmetricBarrier
import proofs.LogRank.TwoMessageLookup
import proofs.LogRank.TwoMessageProtocol
import proofs.LogRank.ProfileRankUpper

/-! A second, interactive announcement restores a logarithmic doubling
certificate simultaneously on every transcript of the symmetric hard family. -/

namespace LogRank.TwoMessageSeparation

open Matrix XorCoverProtocol UniversalCompletion
open TwoStepParameters TwoStepBarrier SymmetricBarrier TwoMessageLookup
open scoped Pointwise

abbrev T (m : ℕ) := Tag (R m) (J m)
abbrev U (m : ℕ) := Reply (Q m)
abbrev first (m : ℕ) (z : Z m) : T m := tag z.2
noncomputable abbrev second (m : ℕ) : T m → Z m → T m × U m := bobMessage (a m)
noncomputable abbrev leaf (m : ℕ) (i : T m) (j : T m × U m) :=
  TwoMessageProtocol.cell (H m) (first m) (second m) i j

theorem tag_size (m : ℕ) (hm : 6 ≤ m) : Fintype.card (T m) ≤ 2^(11+5*m) := by
  rw [Fintype.card_option,Fintype.card_sum,card_R,Fintype.card_fin]
  have e := prep_bound m hm
  have pos : 0 < 2^(rankBits m) := by positivity
  change _ ≤ 2^(11+5*m)
  rw [show 11+5*m=rankBits m+1 by unfold rankBits; omega,pow_succ]
  omega

theorem reply_size (m : ℕ) : Fintype.card (U m) ≤ 2^(5+2*m) := by
  rw [Fintype.card_option,Fintype.card_sum,card_Q]
  have two : Fintype.card Bit = 2 := ZMod.card _
  rw [two,q_pow]
  have c : 4 ≤ 2^(qbits m) := Nat.pow_le_pow_right (by decide : 0<2)
    (show 2 ≤ qbits m by unfold qbits; omega)
  rw [show 5+2*m=qbits m+1 by unfold qbits; omega,pow_succ]
  omega

theorem second_size (m : ℕ) (hm : 6 ≤ m) : Fintype.card (T m × U m) ≤ 2^(16+7*m) := by
  rw [Fintype.card_prod]
  calc _ ≤ 2^(11+5*m)*2^(5+2*m) := Nat.mul_le_mul (tag_size m hm) (reply_size m)
       _ = _ := by rw [← pow_add]; congr 1; omega

theorem row_count (m : ℕ) (i : T m) (j : T m × U m) :
    (rows (leaf m i j)).card ≤ 2^(6+2*m) := by
  let xs := (Subtype.val : TwoMessageProtocol.RowCell (first m) i → Z m)
  let ys := (Subtype.val : TwoMessageProtocol.ColCell (second m) i j → Z m)
  have e := transcript_rows_le (a m) (b m) xs ys i j (fun x ↦ x.property) (fun y ↦ y.property)
  change (rows (leaf m i j)).card ≤ 2*Fintype.card (U m) at e
  calc _ ≤ 2*Fintype.card (U m) := e
       _ ≤ 2*2^(5+2*m) := Nat.mul_le_mul_left _ (reply_size m)
       _ = 2^(6+2*m) := by rw [show 6+2*m=5+2*m+1 by omega,pow_succ,mul_comm]

open Classical in
/-- Fixing the two messages controls both ingredients of the previous
certificate at scale one, including the actual rank on each transcript. -/
theorem two_message_certificate (m : ℕ) (i : T m) (j : T m × U m) :
    Admissible (7+2*m) 1 (rows (leaf m i j)) ∧
      ((leaf m i j).map (Int.castRingHom ℝ)).rank+1 ≤ 2^(7+2*m) := by
  classical
  have row := row_count m i j
  have cap : 2^(6+2*m)+1 ≤ 2^(7+2*m) := by
    rw [show 7+2*m=6+2*m+1 by omega,pow_succ]
    have h : 0 < 2^(6+2*m) := by positivity
    omega
  constructor
  · simp only [Admissible,one_nsmul]
    exact (TwoMessageProtocol.padded_doubling _ _ row).trans (Nat.mul_le_mul_right _ cap)
  · have rank := rank_le_profiles ℝ (leaf m i j)
      (fun x y ↦ SymmetricLookup.binary (M ℤ m) x.val y.val)
    exact (Nat.add_le_add_right (rank.trans row) 1).trans cap

theorem conditional_protocol (m : ℕ) (hm : 6 ≤ m) :
    ∃ p : Protocol (Z m) (Z m), p.cost ≤ 34+14*m ∧ ∀ z w, p.eval z w = H m z w := by
  obtain ⟨p,hp,ev⟩ := TwoMessageProtocol.of_cell_rows (H m) (SymmetricLookup.binary (M ℤ m))
    (first m) (second m) (11+5*m) (16+7*m) (6+2*m) (tag_size m hm) (second_size m hm) (row_count m)
  exact ⟨p,by omega,ev⟩

/-- Adding the two message lengths to the explicit scale-one certificate
still beats every allowed one-message certificate whenever m ≥ 10. -/
theorem two_message_budget (m : ℕ) (hm : 10 ≤ m) :
    let a := 11+5*m
    let b := 16+7*m
    let k := 7+2*m
    let l := 7+2*m
    2*(a+b+(12*k+1*l+4)) < n m := by
  change 2*((11+5*m)+(16+7*m)+(12*(7+2*m)+1*(7+2*m)+4)) < 2^m
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction z with
  | zero => decide
  | succ z ih => rw [show 10+(z+1)=10+z+1 by omega,pow_succ]; omega

end LogRank.TwoMessageSeparation
