import proofs.LogRank.TwoStepRankLower
import proofs.LogRank.SymmetricRowGrowth
import proofs.LogRank.SymmetricColumnGrowth

/-! A symmetric two-step lookup problem for which selecting the first
speaker, a first message, a locally favorable side, and the sumset order
still cannot make the doubling certificate polylogarithmic. -/

namespace LogRank.SymmetricBarrier

open Matrix XorCoverProtocol TwoStepParameters TwoStepLookup TwoStepBarrier UniversalCompletion
open SymmetricLookup
open scoped Pointwise

abbrev Z (m : ℕ) := Vertex (X m) (Y m)
noncomputable abbrev H (m : ℕ) := pair (M ℤ m)
noncomputable abbrev CMat (m : ℕ) (A : Finset (Z m)) := rowCell (M ℤ m) A

theorem cast_M (K : Type*) [Field K] (m : ℕ) : (M ℤ m).map (Int.castRingHom K) = M K m := by
  ext x y
  rcases y with r|⟨j,v⟩ <;> simp [M,table,CodedLookup.readBit,apply_ite]

theorem protocol (m : ℕ) (hm : 6 ≤ m) :
    ∃ pr : Protocol (Z m) (Z m), pr.cost ≤ 34+14*m ∧ ∀ z w, pr.eval z w = H m z w := by
  obtain ⟨p,hp,eqn⟩ := TwoStepBarrier.protocol m hm
  obtain ⟨pr,bound,ev⟩ := pair_protocol _ p eqn
  exact ⟨pr,by omega,ev⟩

theorem rank_bound (K : Type*) [Field K] (m : ℕ) (hm : 6 ≤ m) :
    ((H m).map (Int.castRingHom K)).rank ≤ 2^(22+10*m) := by
  have e := pair_rank K (M ℤ m) (TwoStepLookup.binary (a m) (b m))
  rw [cast_M] at e
  have r := TwoStepBarrier.rank_bound K m hm
  have pos : 0 < 2^(rankBits m) := by positivity
  have count : 2*(M K m).rank+(M K m).rank^2 ≤ 4*(2^(rankBits m))^2 := by
    have sq := Nat.pow_le_pow_left r 2
    have : 2^(rankBits m) ≤ (2^(rankBits m))^2 := Nat.le_self_pow (by decide) _
    omega
  apply e.trans (count.trans_eq _)
  change 2^2*(2^(rankBits m))^2 = 2^(22+10*m)
  rw [← pow_mul,← pow_add]
  congr 1
  unfold rankBits
  omega

private theorem row_budget (m : ℕ) (hm : 6 ≤ m) :
    2^(n m)*(Fintype.card (Z m)+1) ≤ (2^(6*u m))^2 := by
  have nn := n_pos m
  have un : n m ≤ u m := by unfold u; omega
  have pu : p m < u m := by unfold u; omega
  have qu : 12*n m+2 ≤ u m := by
    have ql : 16 ≤ q m := Nat.mul_le_mul_left 16 (Nat.pow_pos nn)
    have jl : 16*n m ≤ jcount m := Nat.mul_le_mul_right _ ql
    have jp : jcount m ≤ p m := Nat.le_mul_of_pos_left _ (by unfold qbits; omega)
    unfold u
    omega
  have yb := (col_bounds m 0 (Fintype.card (Y m)) hm (by omega) (card_Y m).le).2
  have yy : Fintype.card (Y m)+1 ≤ 2^(12*n m) := by
    have yr := (Nat.le_mul_of_pos_left (Fintype.card (Y m)+1) (Nat.two_pow_pos (n m))).trans yb
    convert yr using 1
    rw [← pow_mul]
    congr 1
    omega
  have xx : Fintype.card (X m)+1 ≤ 2^(8*u m+p m+1) := by
    rw [card_X,← pow_add,pow_succ]
    have h : 0 < 2^(8*u m+p m) := by positivity
    omega
  have zz : Fintype.card (Z m) ≤ 2^(8*u m+p m+1+12*n m) := by
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_option,pow_add]
    exact Nat.mul_le_mul xx yy
  have zz' : Fintype.card (Z m)+1 ≤ 2^(8*u m+p m+1+12*n m+1) := by
    rw [pow_succ]
    have h : 0 < 2^(8*u m+p m+1+12*n m) := by positivity
    omega
  apply (Nat.mul_le_mul_left _ zz').trans
  rw [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- One dense fiber supplies a lower bound on the two possible orientations
of the entire restricted matrix, including the extra rows outside the fiber. -/
theorem growth (m : ℕ) (hm : 6 ≤ m) (A : Finset (Z m)) (B : Finset (X m))
    (anchor : ∀ x ∈ B, (some x,none) ∈ A)
    (dense : Fintype.card (X m) ≤ 2^(n m)*B.card) (t : ℕ) (ht : 2*t ≤ n m) :
    Growth (n m) t (rows (CMat m A)) ∧ Growth (n m) t (rows (CMat m A).transpose) := by
  classical
  obtain ⟨many,j,hits⟩ := dense_properties m B dense
  have room := (row_bounds m t _ 0 ht many (Nat.zero_le _)).1
  have rowlow := row_doubling_lower (a m) (b m) B _ _ _ (a_short m) ht room
  have col := col_bounds m t (Fintype.card (Y m)) hm ht (card_Y m).le
  have collow := column_doubling_lower (a m) (b m) B j hits _ _ _ (b_short m) ht
    (by simpa only [V,Fintype.card_fin] using col.1)
  constructor
  · have rowcnt := row_cell_card (M ℤ m) A
    apply growth_of_lower (n m) t (2^(6*u m)) (rows (CMat m A))
    · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right rowcnt 1)).trans (row_budget m hm)
    · exact rowlow.trans (row_double_lower (M ℤ m) A B anchor t)
  · apply column_growth (M ℤ m) A B anchor t (2^(n m*t))
    calc 2^(n m*t)*(Fintype.card (Y m)+1)^t = (2^(n m)*(Fintype.card (Y m)+1))^t := by rw [mul_pow,pow_mul]
         _ ≤ ((2^(6*n m))^2)^t := Nat.pow_le_pow_left col.2 _
         _ = (2^(6*n m))^(2*t) := (pow_mul ..).symm
         _ ≤ _ := collow

/-- An arbitrary cover of all vertices induces a cover of the distinguished
copy of the original Alice inputs, at exactly the same message budget. -/
theorem dense_anchor {T : Type*} [Fintype T] (m : ℕ) (C : T → Finset (Z m))
    (size : Fintype.card T ≤ 2^(n m)) (cover : ∀ z, ∃ i, z ∈ C i) :
    ∃ i, ∃ B : Finset (X m), (∀ x ∈ B, (some x,none) ∈ C i) ∧
      Fintype.card (X m) ≤ 2^(n m)*B.card := by
  classical
  let F (i : T) := (Finset.univ : Finset (X m)).filter (fun x ↦ (some x,none) ∈ C i)
  have cov (x : X m) : ∃ i, x ∈ F i := by
    obtain ⟨i,hi⟩ := cover (some x,none)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have posX : 0 < Fintype.card (X m) := by rw [card_X]; positivity
  obtain ⟨i,hi⟩ := AddressCellDensity.exists_dense_member (n m) Finset.univ F
    (Finset.card_pos.mp (by simpa only [Finset.card_univ] using posX)) size (fun x _ ↦ cov x)
  exact ⟨i,F i,fun _ hx ↦ (Finset.mem_filter.mp hx).2,by simpa only [Finset.card_univ] using hi⟩

theorem dense_rank_lower (K : Type*) [Field K] (m : ℕ) (A : Finset (Z m)) (B : Finset (X m))
    (anchor : ∀ x ∈ B, (some x,none) ∈ A) (hd : Fintype.card (X m) ≤ 2^(n m)*B.card) :
    8*n m ≤ ((CMat m A).map (Int.castRingHom K)).rank := by
  obtain ⟨_,j,hits⟩ := dense_properties m B hd
  have code := column_count_le_rank K (a m) (b m) B j hits (n m) (n_pos m) (b_short m)
  have code' : 8*n m ≤ (cell K m B).rank :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa only [V,Fintype.card_fin] using code)
  have sub := anchor_rank_lower K (M ℤ m) (TwoStepLookup.binary _ _) A B anchor
  have eqn : ((M ℤ m).submatrix (Subtype.val : B → X m) id).map (Int.castRingHom K) = cell K m B := by
    change ((M ℤ m).map (Int.castRingHom K)).submatrix _ _ = _
    rw [cast_M]
    rfl
  rw [eqn] at sub
  exact code'.trans sub

/-- Whichever party sends the initial message, symmetry identifies the
conditioned matrix with this row restriction or its transpose. At every
nonzero scale the cheaper choice of local orientation obeys the same bound. -/
theorem either_opener_barrier {T : Type*} [Fintype T] (m : ℕ) (hm : 6 ≤ m)
    (C : T → Finset (Z m)) (size : Fintype.card T ≤ 2^(n m)) (cover : ∀ z, ∃ i, z ∈ C i) :
    ∃ i, 8*n m ≤ ((CMat m (C i)).map (Int.castRingHom ℝ)).rank ∧
      ∀ t k l : ℕ, 0<t → ((CMat m (C i)).map (Int.castRingHom ℝ)).rank+1 ≤ 2^l →
      (Admissible k t (rows (CMat m (C i))) ∨ Admissible k t (rows (CMat m (C i)).transpose)) →
      n m ≤ 2*(12*k+t*l+4) := by
  obtain ⟨i,B,anchor,hd⟩ := dense_anchor m C size cover
  have rank := dense_rank_lower ℝ m (C i) B anchor hd
  refine ⟨i,rank,fun t k l ht hl admissible ↦ ?_⟩
  have lp : 0<l := by
    by_contra! h
    have eqn : l=0 := by omega
    rw [eqn,pow_zero] at hl
    have := n_pos m
    omega
  rcases admissible with row | col
  · exact budget_lower _ _ _ _ _ ht lp (fun h ↦ (growth m hm (C i) B anchor hd t h).1) row
  · exact budget_lower _ _ _ _ _ ht lp (fun h ↦ (growth m hm (C i) B anchor hd t h).2) col

/-- The actual deterministic protocol on each dense cell costs only
logarithmically many bits in that same cell's real rank. -/
theorem cheap_on_dense_cell (m : ℕ) (hm : 6 ≤ m) (A : Finset (Z m)) (B : Finset (X m))
    (anchor : ∀ x ∈ B, (some x,none) ∈ A) (hd : Fintype.card (X m) ≤ 2^(n m)*B.card)
    (l : ℕ) (hl : ((CMat m A).map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ pr : Protocol A (Z m), pr.cost ≤ 34+14*l ∧ ∀ x y, pr.eval x y = CMat m A x y := by
  have rank := dense_rank_lower ℝ m A B anchor hd
  have enough : n m ≤ 2^l := by omega
  have ml := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp enough
  obtain ⟨p,bound,correct⟩ := protocol m hm
  refine ⟨p.restrict Subtype.val id,?_,?_⟩
  · rw [Protocol.cost_restrict]
    omega
  · intro x y
    rw [Protocol.eval_restrict]
    exact correct x.val y

/-- The certificate on the bad cell is a power of the full matrix rank
up to an absolute numerical constant. -/
theorem polynomial_loss (m B : ℕ) (hm : 6 ≤ m) (hB : n m ≤ 2*B) :
    ((H m).map (Int.castRingHom ℝ)).rank ≤ 2^32*B^10 := by
  calc _ ≤ 2^(22+10*m) := rank_bound ℝ m hm
       _ = 2^22*(n m)^10 := by unfold n; rw [pow_add,Nat.mul_comm 10 m,pow_mul]
       _ ≤ 2^22*(2*B)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 10)
       _ = _ := by rw [mul_pow,← mul_assoc,← pow_add]

theorem column_opening_is_transpose (m : ℕ) (A : Finset (Z m)) :
    (H m).submatrix id (Subtype.val : A → Z m) = (CMat m A).transpose := by
  ext x y
  exact congrFun (congrFun (symmetric (M ℤ m)) y.val) x

end LogRank.SymmetricBarrier
