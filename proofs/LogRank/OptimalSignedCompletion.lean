import proofs.LogRank.UniversalCompletion
import Mathlib.Tactic.FinCases

/-! The log-rank problem reduces to Boolean matrices that admit a signed
rectangle decomposition of length exactly their rank over every field. -/

namespace LogRank.OptimalSignedCompletion

open Matrix LogRank.FieldIndependent LogRank.UniversalCompletion

abbrev Slot (S : Type*) := Fin 3 × S

def marker (K : Type*) [Zero K] [One K] {S : Type*} [DecidableEq S] :
    Matrix (Slot S) (Slot S) K := fun i j ↦
  if i.2 = j.2 ∧ ((i.1 = 0 ∧ j.1 ≠ 1) ∨ (i.1 = 1 ∧ j.1 = 1) ∨ (i.1 = 2 ∧ j.1 ≠ 2))
  then 1 else 0

def complete {X Y S K : Type*} [DecidableEq S] [Zero K] [One K]
    (C : Matrix X S K) (P Q : Matrix S Y K) (M : Matrix X Y K) :
    Matrix (Slot S ⊕ X) (Slot S ⊕ Y) K :=
  fromBlocks (marker K) (fun i j ↦ if i.1 = 1 then Q i.2 j else P i.2 j)
    (fun i j ↦ if j.1 = 0 then C i j.2 else 0) M

theorem original {X Y S K : Type*} [DecidableEq S] [Zero K] [One K]
    (C : Matrix X S K) (P Q : Matrix S Y K) (M : Matrix X Y K) :
    (complete C P Q M).submatrix Sum.inr Sum.inr = M := rfl

theorem complete_binary {X Y S : Type*} [DecidableEq S]
    {C : Matrix X S ℤ} {P Q : Matrix S Y ℤ} {M : Matrix X Y ℤ}
    (hC : Binary C) (hP : Binary P) (hQ : Binary Q) (hM : Binary M) :
    Binary (complete C P Q M) := by
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · simp [complete, marker]; tauto
  · by_cases h : i.1 = 1 <;> simp [complete, h] <;> first | exact hP _ _ | exact hQ _ _
  · by_cases h : j.1 = 0 <;> simp [complete, h]; exact hC _ _
  · exact hM i j

/-- The three coordinates in a single block have signs +,+,−. -/
def left {X S K : Type*} [DecidableEq S] [Zero K] [One K] (C : Matrix X S K) :
    Matrix (Slot S ⊕ X) (Slot S) K
  | .inl i, k => if i.2 = k.2 ∧ (i.1 = k.1 ∨ i.1 = 2) then 1 else 0
  | .inr x, k => if k.1 = 1 then 0 else C x k.2

def right {Y S K : Type*} [DecidableEq S] [Zero K] [One K] (P Q : Matrix S Y K) :
    Matrix (Slot S) (Slot S ⊕ Y) K
  | k, .inl j => if k.2 = j.2 ∧ (k.1 = j.1 ∨ (k.1 = 0 ∧ j.1 = 2)) then 1 else 0
  | k, .inr y => if k.1 = 0 then P k.2 y else Q k.2 y

def sign {S : Type*} (k : Slot S) : Bool := decide (k.1 ≠ 2)

def signedRows {S Y K : Type*} [Neg K] (s : S → Bool) (R : Matrix S Y K) :
    Matrix S Y K := fun i j ↦ if s i then R i j else -R i j

theorem factors_binary {X Y S : Type*} [DecidableEq S] {C : Matrix X S ℤ} {P Q : Matrix S Y ℤ}
    (hC : Binary C) (hP : Binary P) (hQ : Binary Q) :
    Binary (left C) ∧ Binary (right P Q) := by
  constructor
  · intro i k
    rcases i with i|x
    · simp [left]; tauto
    · by_cases h : k.1 = 1 <;> simp [left, h]; exact hC _ _
  · intro k j
    rcases j with j|y
    · simp [right]; tauto
    · by_cases h : k.1 = 0 <;> simp [right, h] <;> first | exact hP _ _ | exact hQ _ _

theorem factor {X Y S K : Type*} [Fintype S] [DecidableEq S] [Ring K]
    (C : Matrix X S K) (P Q : Matrix S Y K) (M : Matrix X Y K) (hM : M = C * (P-Q)) :
    complete C P Q M = left C * signedRows sign (right P Q) := by
  ext i j
  rcases i with ⟨i,a⟩|x <;> rcases j with ⟨j,b⟩|y
  · fin_cases i <;> fin_cases j <;> by_cases h : a = b <;>
      simp [complete, marker, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        left, right, signedRows, sign, ite_mul, h]
  · fin_cases i <;>
      simp [complete, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        left, right, signedRows, sign, ite_mul]
  · fin_cases j <;>
      simp [complete, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        left, right, signedRows, sign, mul_ite, mul_neg, Finset.sum_neg_distrib]
  · simp [complete, hM, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        left, right, signedRows, sign, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, sub_eq_add_neg, mul_add, Finset.sum_add_distrib]

theorem marker_rank (K S : Type*) [Field K] [Fintype S] [DecidableEq S] :
    (marker K : Matrix (Slot S) (Slot S) K).rank = 3*Fintype.card S := by
  have ker : LinearMap.ker (marker K : Matrix (Slot S) (Slot S) K).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    funext k
    rcases k with ⟨k,a⟩
    have e₀ := congrFun hv (0,a)
    have e₁ := congrFun hv (1,a)
    have e₂ := congrFun hv (2,a)
    simp [marker, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three, ite_mul] at e₀ e₁ e₂
    fin_cases k <;> simp_all
  have e := (marker K : Matrix (Slot S) (Slot S) K).mulVecLin.finrank_range_add_finrank_ker
  rw [ker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at e
  exact e

theorem complete_rank {X Y S K : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    [Field K] (C : Matrix X S K) (P Q : Matrix S Y K) (M : Matrix X Y K) (hM : M = C*(P-Q)) :
    (complete C P Q M).rank = 3*Fintype.card S := by
  classical
  let A := complete C P Q M
  let E := fromCols (1 : Matrix (Slot S) (Slot S) K) (0 : Matrix (Slot S) X K)
  let F := fromRows (1 : Matrix (Slot S) (Slot S) K) (0 : Matrix Y (Slot S) K)
  have select : (E * A) * F = marker K := by
    simp [E, F, A, complete, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  have low := (rank_mul_le_left (E*A) F).trans (rank_mul_le_right E A)
  rw [select, marker_rank] at low
  refine le_antisymm ?_ low
  rw [factor C P Q M hM]
  simpa [Fintype.card_prod] using
    (rank_mul_le_left (left C) (signedRows sign (right P Q))).trans (rank_le_card_width (left C))


theorem cast_complete {X Y S : Type*} [DecidableEq S] (F : Type*) [Field F]
    (C : Matrix X S ℤ) (P Q : Matrix S Y ℤ) (M : Matrix X Y ℤ) :
    (complete C P Q M).map (Int.castRingHom F) = complete (C.map (Int.castRingHom F))
      (P.map (Int.castRingHom F)) (Q.map (Int.castRingHom F)) (M.map (Int.castRingHom F)) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [complete, marker, Matrix.map_apply]

theorem signed_factor_lower {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T]
    (F : Type*) [Field F] (M : Matrix X Y ℤ) (L : Matrix X T ℤ) (R : Matrix T Y ℤ)
    (sgn : T → Bool) (h : M = L * signedRows sgn R) :
    (M.map (Int.castRingHom F)).rank ≤ Fintype.card T := by
  let φ := Int.castRingHom F
  have e : M.map φ = L.map φ * (signedRows sgn R).map φ := by
    ext i j
    simp [h, φ, Matrix.map_apply, Matrix.mul_apply]
  change (M.map φ).rank ≤ _
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

universe w

/-- The same signed decomposition is optimal over every field. Its size is
O(r log r), and protocols on the completed matrix restrict to the original one. -/
theorem universal_optimal_signed {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : Type*) [Field K] [CharZero K] (M : Matrix X Y ℤ) (hM : Binary M) :
    let r := (M.map (Int.castRingHom K)).rank
    ∃ s : Finset Y, ∃ N : Matrix (Slot s ⊕ X) (Slot s ⊕ Y) ℤ,
      Binary N ∧ N.submatrix Sum.inr Sum.inr = M ∧
      (∃ L : Matrix (Slot s ⊕ X) (Slot s) ℤ, ∃ R : Matrix (Slot s) (Slot s ⊕ Y) ℤ,
        Binary L ∧ Binary R ∧ N = L * signedRows sign R) ∧
      3*s.card ≤ 6*r*((r+7).log2+1) ∧
      (∀ (F : Type w) [Field F], (N.map (Int.castRingHom F)).rank = 3*s.card) ∧
      (∀ p : Protocol (Slot s ⊕ X) (Slot s ⊕ Y), (∀ i j, p.eval i j = N i j) →
        ∃ q : Protocol X Y, q.cost = p.cost ∧ ∀ i j, q.eval i j = M i j) := by
  obtain ⟨s,hs,P,Q,hP,hQ,hf⟩ := LogRank.SignedDecomposition.signed_factorization K M hM
  let C := M.submatrix id (fun i : s ↦ i.val)
  have hC : Binary C := fun i j ↦ hM i j
  have hfa : M = C*(P-Q) := hf
  have ⟨hl,hr⟩ := factors_binary hC hP hQ
  refine ⟨s,complete C P Q M, complete_binary hC hP hQ hM, original _ _ _ _,
    ⟨left C, right P Q, hl, hr, factor C P Q M hfa⟩, ?_, ?_, ?_⟩
  · have h := LogRank.SignedDecomposition.near_linear_size hs
    nlinarith
  · intro F _
    rw [cast_complete, ← Fintype.card_coe]
    apply complete_rank
    ext i j
    simp [hfa, Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply]
  · intro p hp
    exact Protocol.submatrix_protocol _ Sum.inr Sum.inr p hp

end LogRank.OptimalSignedCompletion
