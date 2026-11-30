import proofs.LogRank.FieldRankGadgets
import proofs.LogRank.ModThreeIntersection
import proofs.LogRank.TernaryProfiles

/-! Exact public-output deterministic communication cost of the stacked
residue-of-intersection matrix. Each bit is a query in a binary protocol tree,
and both parties read the same output from its leaf. -/

namespace LogRank.ResidueProtocol

open Matrix LogRank.UniversalCompletion LogRank.ModThreeIntersection

private theorem select_rows_rank {X Y : Type*} [Fintype X] [Fintype Y]
    (a : X → Bool) (M N : Matrix X Y ℚ) :
    (Matrix.of (fun i j ↦ if a i then M i j else N i j)).rank ≤ M.rank + N.rank := by
  classical
  let D : Matrix X X ℚ := diagonal (fun i ↦ if a i then 1 else 0)
  let E : Matrix X X ℚ := diagonal (fun i ↦ if a i then 0 else 1)
  let U := fromCols D E
  let T := fromBlocks M (0 : Matrix X Y ℚ) (0 : Matrix X Y ℚ) N
  let V := fromRows (1 : Matrix Y Y ℚ) (1 : Matrix Y Y ℚ)
  have e : (U * T) * V = Matrix.of (fun i j ↦ if a i then M i j else N i j) := by
    simp only [U, T, V, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
      Matrix.mul_one, add_zero, zero_add]
    ext i j
    cases h : a i <;> simp [D, E, h, Matrix.diagonal_mul]
  have h := (Matrix.rank_mul_le_left (U*T) V).trans (Matrix.rank_mul_le_right U T)
  rwa [e, show T.rank = M.rank + N.rank from LogRank.FieldRankGadgets.rank_block_sum M N] at h

private theorem select_cols_rank {X Y : Type*} [Fintype X] [Fintype Y]
    (a : Y → Bool) (M N : Matrix X Y ℚ) :
    (Matrix.of (fun i j ↦ if a j then M i j else N i j)).rank ≤ M.rank + N.rank := by
  have h := select_rows_rank a M.transpose N.transpose
  rw [Matrix.rank_transpose, Matrix.rank_transpose] at h
  rw [← Matrix.rank_transpose]
  exact h

def indicator {X Y : Type*} (p : Protocol X Y) (z : ℤ) : Matrix X Y ℚ :=
  Matrix.of (fun i j ↦ if p.eval i j = z then 1 else 0)

def leaves {X Y : Type*} (z : ℤ) : Protocol X Y → ℕ
  | .leaf w => if w = z then 1 else 0
  | .alice _ l r | .bob _ l r => leaves z l + leaves z r

theorem rank_le_leaves {X Y : Type*} [Fintype X] [Fintype Y] (p : Protocol X Y) (z : ℤ) :
    (indicator p z).rank ≤ leaves z p := by
  classical
  induction p with
  | leaf w =>
    by_cases h : w = z
    · let U : Matrix X Unit ℚ := fun _ _ ↦ 1
      let V : Matrix Unit Y ℚ := fun _ _ ↦ 1
      have e : indicator (.leaf w : Protocol X Y) z = U*V := by
        ext i j
        simp [indicator, Protocol.eval, h, U, V, Matrix.mul_apply]
      rw [e]
      simpa [leaves, h] using (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
    · have e : indicator (.leaf w : Protocol X Y) z = 0 := by
        ext i j
        simp [indicator, Protocol.eval, h]
      simp [e, leaves, h]
  | alice q l r hl hr =>
    have e : indicator (.alice q l r) z =
        Matrix.of (fun i j ↦ if q i then indicator l z i j else indicator r z i j) := by
      ext i j
      cases h : q i <;> simp [indicator, Protocol.eval, h]
    rw [e]
    exact (select_rows_rank ..).trans (Nat.add_le_add hl hr)
  | bob q l r hl hr =>
    have e : indicator (.bob q l r) z =
        Matrix.of (fun i j ↦ if q j then indicator l z i j else indicator r z i j) := by
      ext i j
      cases h : q j <;> simp [indicator, Protocol.eval, h]
    rw [e]
    exact (select_cols_rank ..).trans (Nat.add_le_add hl hr)

theorem leaves_bound {X Y : Type*} (p : Protocol X Y) :
    leaves 0 p + leaves 1 p ≤ 2^p.cost := by
  induction p with
  | leaf w =>
    by_cases h : w = 0
    · simp [h, leaves, Protocol.cost]
    · by_cases h' : w = 1 <;> simp [h, h', leaves, Protocol.cost]
  | alice _ l r hl hr | bob _ l r hl hr =>
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left l.cost r.cost)
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right l.cost r.cost)
    simp only [leaves, Protocol.cost, pow_succ]
    omega

/-- Ranks of the two output indicators give separate lower bounds on the number
of leaves bearing each output. -/
theorem two_colour_rank_bound {X Y : Type*} [Fintype X] [Fintype Y] (p : Protocol X Y) :
    (indicator p 0).rank + (indicator p 1).rank ≤ 2^p.cost :=
  (Nat.add_le_add (rank_le_leaves p 0) (rank_le_leaves p 1)).trans (leaves_bound p)

def miss (n : ℕ) : Matrix (Word n × Fin 3) (Word n) ℚ :=
  Matrix.of (fun x y ↦ if residue n x.1 y = x.2 then 0 else 1)

theorem complement_full_rank (n : ℕ) : (miss n).rank = 2^n := by
  have ker : LinearMap.ker (miss n).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have w (x : Word n) (j : Fin 3) : weight n x c j = ∑ y, c y := by
      have e := congrFun hc (x,j)
      change (∑ y, (if residue n x y = j then 0 else 1 : ℚ) * c y) = 0 at e
      calc weight n x c j = weight n x c j + ∑ y, (if residue n x y = j then 0 else 1 : ℚ) * c y := by rw [e, add_zero]
           _ = _ := by
             rw [weight, ← Finset.sum_add_distrib]
             apply Finset.sum_congr rfl
             intro y _
             by_cases he : residue n x y = j <;> simp [he]
    have e := sum_weight n (emptyWord n) c
    simp only [Fin.sum_univ_three, w] at e
    apply weight_injective (by norm_num : (3 : ℚ) ≠ 0)
    intro x j
    rw [w]
    linarith
  have e := (miss n).mulVecLin.finrank_range_add_finrank_ker
  rw [ker, finrank_bot, add_zero, Module.finrank_pi, card_word] at e
  exact e

def sendWord {X : Type*} : (n : ℕ) → (X → Word n → Bool) → Protocol X (Word n)
  | 0, f => .alice (fun x ↦ f x ()) (.leaf 1) (.leaf 0)
  | n+1, f => .bob (fun y ↦ y.1)
      ((sendWord n (fun x y ↦ f x (true,y))).restrict id Prod.snd)
      ((sendWord n (fun x y ↦ f x (false,y))).restrict id Prod.snd)

theorem sendWord_cost {X : Type*} (n : ℕ) (f : X → Word n → Bool) :
    (sendWord n f).cost = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sendWord, Protocol.cost, Protocol.cost_restrict, ih]

theorem sendWord_eval {X : Type*} (n : ℕ) (f : X → Word n → Bool) (x : X) (y : Word n) :
    (sendWord n f).eval x y = if f x y then 1 else 0 := by
  induction n with
  | zero => cases y; rfl
  | succ n ih =>
    rcases y with ⟨b,y⟩
    cases b <;> simp [sendWord, Protocol.eval, Protocol.eval_restrict, ih]

/-- Exact optimal interactive cost with the output visible to both parties. -/
theorem exact_cost (n : ℕ) :
    (∃ p : Protocol (Word n × Fin 3) (Word n), p.cost = n+1 ∧
      ∀ x y, p.eval x y = hits ℤ n x y) ∧
    (∀ p : Protocol (Word n × Fin 3) (Word n), (∀ x y, p.eval x y = hits ℤ n x y) →
      n+1 ≤ p.cost) := by
  constructor
  · let f (x : Word n × Fin 3) (y : Word n) := decide (residue n x.1 y = x.2)
    exact ⟨sendWord n f, sendWord_cost n f, fun x y ↦ by simp [sendWord_eval, f, hits]⟩
  · intro p hp
    have ez : indicator p 0 = miss n := by
      ext x y
      by_cases h : residue n x.1 y = x.2 <;> simp [indicator, hp, miss, hits, h]
    have eo : indicator p 1 = hits ℚ n := by
      ext x y
      by_cases h : residue n x.1 y = x.2 <;> simp [indicator, hp, hits, h]
    have h := two_colour_rank_bound p
    rw [ez, eo, complement_full_rank, full_rank (by norm_num)] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [pow_succ, Nat.mul_two] using h)

private theorem encode_column {X B : Type*} [Fintype B] (n : ℕ)
    (hn : Fintype.card B ≤ 2^n) (f : X → B → Bool) :
    ∃ p : Protocol X B, p.cost = n+1 ∧ ∀ x b, p.eval x b = if f x b then 1 else 0 := by
  classical
  let enc : B ↪ Word n := ((Fintype.equivFin B).toEmbedding.trans
    (Fin.castLEEmb (by simpa [card_word] using hn : Fintype.card B ≤ Fintype.card (Word n)))).trans
      (Fintype.equivFin (Word n)).symm.toEmbedding
  let g (x : X) (w : Word n) := if h : ∃ j, enc j = w then f x h.choose else false
  refine ⟨(sendWord n g).restrict id enc, by rw [Protocol.cost_restrict, sendWord_cost], ?_⟩
  intro x b
  rw [Protocol.eval_restrict, sendWord_eval]
  have hj : ∃ j, enc j = enc b := ⟨b,rfl⟩
  simp only [g, id_eq, dif_pos hj, enc.injective hj.choose_spec]

def swap {X Y : Type*} : Protocol X Y → Protocol Y X
  | .leaf z => .leaf z
  | .alice q l r => .bob q (swap l) (swap r)
  | .bob q l r => .alice q (swap l) (swap r)

theorem swap_cost {X Y : Type*} (p : Protocol X Y) : (swap p).cost = p.cost := by
  induction p <;> simp_all [swap, Protocol.cost]

theorem swap_eval {X Y : Type*} (p : Protocol X Y) (x : X) (y : Y) :
    (swap p).eval y x = p.eval x y := by
  induction p <;> simp_all [swap, Protocol.eval]

/-- Communicate the shorter ternary profile encoding, then announce the output.
The original input matrix may contain repeated rows and columns. -/
theorem ternary_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (n : ℕ)
    (hn : 4 * 3^(M.map (Int.castRingHom (ZMod 3))).rank ≤ 2^(2*n)) :
    ∃ p : Protocol X Y, p.cost ≤ n+1 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  let A := M.map (Int.castRingHom (ZMod 3))
  have hA : ∀ x y, A x y = 0 ∨ A x y = 1 := by
    intro x y
    rcases hM x y with h|h <;> simp [A, h]
  obtain ⟨S,T,a,b,hst,hab⟩ := LogRank.TernaryProfiles.rank_profiles A hA
  let f (s : S) (t : T) := decide (LogRank.TernaryProfiles.dot A.rank s.val t.val = 1)
  have hf (x : X) (y : Y) : (if f (a x) (b y) then (1:ℤ) else 0) = M x y := by
    simp only [f, hab, decide_eq_true_eq]
    rcases hM x y with h|h <;> simp [A, h]
  have hp : S.card * T.card ≤ (2^n)*(2^n) := hst.trans (by simpa [two_mul, pow_add] using hn)
  by_cases hT : T.card ≤ 2^n
  · obtain ⟨p,hc,he⟩ := encode_column n (by simpa using hT : Fintype.card T ≤ 2^n) f
    refine ⟨p.restrict a b, by simp [Protocol.cost_restrict, hc], ?_⟩
    intro x y
    rw [Protocol.eval_restrict, he, hf]
  · have hS : S.card ≤ 2^n := by
      by_contra hb
      have h₁ := Nat.lt_of_not_ge hb
      have h₂ := Nat.lt_of_not_ge hT
      exact (not_lt_of_ge hp) ((Nat.mul_self_lt_mul_self (lt_min h₁ h₂)).trans_le
        (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)))
    obtain ⟨p,hc,he⟩ := encode_column n (by simpa using hS : Fintype.card S ≤ 2^n) (fun t s ↦ f s t)
    refine ⟨(swap p).restrict a b, by simp [Protocol.cost_restrict, swap_cost, hc], ?_⟩
    intro x y
    rw [Protocol.eval_restrict, swap_eval, he, hf]

end LogRank.ResidueProtocol
