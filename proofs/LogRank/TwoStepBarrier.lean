import proofs.LogRank.TwoStepParameters
import proofs.LogRank.TwoStepProtocol
import proofs.LogRank.AddressCellDensity
import proofs.LogRank.GaloisMomentRows

/-! A logarithmic-cost lookup problem with no small-doubling side after an
arbitrary low-cost initial message by Alice. -/

namespace LogRank.TwoStepBarrier

open Matrix XorCoverProtocol TwoStepParameters TwoStepLookup UniversalCompletion
open scoped Pointwise

abbrev I (m : ℕ) := Fin (2^(8*u m))
abbrev R (m : ℕ) := Fin (2*n m) × Fin (8*u m)
abbrev J (m : ℕ) := Fin (jcount m)
abbrev Q (m : ℕ) := Fin (2*n m) × Fin (8*n m)
abbrev V (m : ℕ) := Fin (2^(8*n m))
abbrev X (m : ℕ) := Alice (I m) (J m) (Q m)
abbrev Y (m : ℕ) := Bob (R m) (J m) (V m)

private theorem su_pos (m : ℕ) : 0 < 8*u m := by unfold u; positivity
private theorem sn_pos (m : ℕ) : 0 < 8*n m := Nat.mul_pos (by decide) (n_pos m)

noncomputable def a (m : ℕ) : I m → Row (R m) :=
  (VandermondeRows.exists_binary_short_sum_code (8*u m) (n m) (su_pos m)).choose
noncomputable def b (m : ℕ) : V m → Row (Q m) :=
  (VandermondeRows.exists_binary_short_sum_code (8*n m) (n m) (sn_pos m)).choose
theorem a_short (m : ℕ) : ShortSumInjective (a m) (n m) :=
  (VandermondeRows.exists_binary_short_sum_code (8*u m) (n m) (su_pos m)).choose_spec
theorem b_short (m : ℕ) : ShortSumInjective (b m) (n m) :=
  (VandermondeRows.exists_binary_short_sum_code (8*n m) (n m) (sn_pos m)).choose_spec
noncomputable abbrev M (K : Type*) [Zero K] [One K] (m : ℕ) : Matrix (X m) (Y m) K := table K (a m) (b m)
noncomputable abbrev cell (K : Type*) [Zero K] [One K] (m : ℕ) (A : Finset (X m)) :=
  restricted K (a m) (b m) A

theorem card_R (m : ℕ) : Fintype.card (R m) = rcount m := by
  simp only [R,Fintype.card_prod,Fintype.card_fin]; unfold rcount; ring
theorem card_Q (m : ℕ) : Fintype.card (Q m) = q m := by
  simp only [Q,Fintype.card_prod,Fintype.card_fin]; unfold q; ring
theorem card_X (m : ℕ) : Fintype.card (X m) = 2^(8*u m)*2^(p m) := by
  rw [Fintype.card_prod,Fintype.card_fun,card_Q,q_pow, Fintype.card_fin, Fintype.card_fin,p,pow_mul 2 (qbits m)]
theorem card_Y (m : ℕ) : Fintype.card (Y m) = rcount m+jcount m*2^(8*n m) := by
  rw [Fintype.card_sum,card_R,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem rank_bound (K : Type*) [Field K] (m : ℕ) (hm : 6 ≤ m) :
    (M K m).rank ≤ 2^(rankBits m) := by
  apply (rank_upper (J := J m) K (a m) (b m)).trans
  simpa only [card_R,card_Q,J,Fintype.card_fin] using width_bound m hm

theorem protocol (m : ℕ) (hm : 6 ≤ m) :
    ∃ pr : Protocol (X m) (Y m), pr.cost ≤ 15+7*m ∧ ∀ x y, pr.eval x y = M ℤ m x y := by
  obtain ⟨pr,hpr,ev⟩ := short_protocol (J := J m) (a m) (b m) (rankBits m) (qbits m)
    (by simpa only [card_R,J,Fintype.card_fin] using prep_bound m hm)
    (by rw [card_Q,q_pow])
  exact ⟨pr,hpr.trans (by unfold rankBits qbits; omega),ev⟩

theorem dense_properties (m : ℕ) (A : Finset (X m)) (hd : Fintype.card (X m) ≤ 2^(n m)*A.card) :
    2^(8*u m) ≤ 2^(n m)*(wordIndices A).card ∧
      ∃ j, ∀ q, ∃ x ∈ A, x.2 j = q := by
  classical
  have npos := n_pos m
  have qpos : 2 ≤ Fintype.card (Q m) := by rw [card_Q]; unfold q; nlinarith [Nat.pow_le_pow_left npos 2]
  obtain ⟨ww,j,hits⟩ := @AddressCellDensity.dense_cell_properties (I m) (J m) (Q m) _ _ _ _ (Classical.decEq _) A (n m) npos qpos
    (by rw [card_Q,Fintype.card_fin])
    (by simpa only [X,Alice,Fintype.card_prod,Fintype.card_fun] using hd)
  exact ⟨by simpa only [I,Fintype.card_fin,wordIndices] using ww,j,hits⟩

def Growth {D : Type*} [AddCommMonoid D] [DecidableEq D] (n t : ℕ) (P : Finset D) : Prop :=
  2^(n*t)*(t • insert 0 P).card ≤ ((t • insert 0 P)+(t • insert 0 P)).card

def Admissible {D : Type*} [AddCommMonoid D] [DecidableEq D] (k t : ℕ) (P : Finset D) : Prop :=
  ((t • insert 0 P)+(t • insert 0 P)).card ≤ 2^k*(t • insert 0 P).card

theorem growth_of_lower {D : Type*} [AddCommMonoid D] [DecidableEq D] (n t L : ℕ)
    (P : Finset D) (budget : 2^n*(P.card+1) ≤ L^2)
    (low : L^(2*t) ≤ ((t • insert 0 P)+(t • insert 0 P)).card) : Growth n t P := by
  calc 2^(n*t)*(t • insert 0 P).card ≤ 2^(n*t)*(P.card+1)^t :=
         Nat.mul_le_mul_left _ (padded_sumset_upper P t)
       _ = (2^n*(P.card+1))^t := by rw [mul_pow,pow_mul]
       _ ≤ (L^2)^t := Nat.pow_le_pow_left budget t
       _ = L^(2*t) := (pow_mul ..).symm
       _ ≤ _ := low

theorem cell_growth (m : ℕ) (hm : 6 ≤ m) (A : Finset (X m))
    (hd : Fintype.card (X m) ≤ 2^(n m)*A.card) (t : ℕ) (ht : 2*t ≤ n m) :
    Growth (n m) t (rows (cell ℤ m A)) ∧ Growth (n m) t (rows (cell ℤ m A).transpose) := by
  classical
  obtain ⟨many,j,hits⟩ := dense_properties m A hd
  obtain ⟨countR,countC⟩ := profile_upper (a m) (b m) A
  have cnt := (Finset.card_le_univ A).trans_eq (card_X m)
  obtain ⟨rr,rb⟩ := row_bounds m t _ _ ht many (countR.trans cnt)
  obtain ⟨cr,cb⟩ := col_bounds m t _ hm ht (countC.trans_eq (card_Y m))
  exact ⟨growth_of_lower _ _ _ _ rb (row_doubling_lower _ _ _ _ _ _ (a_short m) ht rr),
    growth_of_lower _ _ _ _ cb (column_doubling_lower _ _ _ j hits _ _ _ (b_short m) ht
      (by simpa only [V,Fintype.card_fin] using cr))⟩

theorem budget_lower {D : Type*} [AddCommMonoid D] [DecidableEq D]
    (n : ℕ) (P : Finset D) (t k l : ℕ) (ht : 0<t) (hl : 0<l)
    (grow : 2*t≤n → Growth n t P) (cert : Admissible k t P) :
    n ≤ 2*(12*k+t*l+4) := by
  by_cases small : 2*t≤n
  · have pos : 0 < (t • insert 0 P).card :=
      Finset.card_pos.mpr (Finset.Nonempty.nsmul (Finset.insert_nonempty _ _))
    have x := Nat.le_of_mul_le_mul_right (le_trans (grow small) cert) pos
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp x
    have := Nat.le_mul_of_pos_right n ht
    omega
  · have := Nat.le_mul_of_pos_right t hl
    omega

/-- One member of every cover with at most 2^n messages defeats both choices
of orientation, all orders of the sumset, and the actual rank after restriction. -/
theorem adaptive_side_barrier {K : Type*} [Fintype K] (m : ℕ) (hm : 6 ≤ m)
    (C : K → Finset (X m)) (size : Fintype.card K ≤ 2^(n m)) (cover : ∀ x, ∃ i, x ∈ C i) :
    ∃ i, ∀ t k l : ℕ, 0<t → (cell ℝ m (C i)).rank+1 ≤ 2^l →
      (Admissible k t (rows (cell ℤ m (C i))) ∨ Admissible k t (rows (cell ℤ m (C i)).transpose)) →
      n m ≤ 2*(12*k+t*l+4) := by
  classical
  have posX : 0 < Fintype.card (X m) := by rw [card_X]; positivity
  obtain ⟨i,hi⟩ := AddressCellDensity.exists_dense_member (n m) Finset.univ C
    (Finset.card_pos.mp (by simpa only [Finset.card_univ] using posX)) size (fun x _ ↦ cover x)
  rw [Finset.card_univ] at hi
  obtain ⟨_,j,hits⟩ := dense_properties m (C i) hi
  have rpos := restricted_rank_pos ℝ (a m) (b m) (C i) j hits (n m) (n_pos m) (b_short m)
    (0 : V m)
  refine ⟨i,fun t k l ht hl cert ↦ ?_⟩
  change 0 < (cell ℝ m (C i)).rank at rpos
  have lp : 0<l := by
    by_contra! h
    have eqn : l=0 := by omega
    rw [eqn,pow_zero] at hl
    omega
  rcases cert with row | col
  · exact budget_lower _ _ _ _ _ ht lp (fun h ↦ (cell_growth m hm (C i) hi t h).1) row
  · exact budget_lower _ _ _ _ _ ht lp (fun h ↦ (cell_growth m hm (C i) hi t h).2) col

end LogRank.TwoStepBarrier
