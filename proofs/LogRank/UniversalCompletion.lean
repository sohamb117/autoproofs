import proofs.LogRank.FieldIndependentCompletion
import proofs.LogRank.SignedDecomposition
import proofs.LogRank.ProfileProtocol

/-! Every finite Boolean communication matrix embeds in one with a determinant-one
maximal minor, with near-linear rank overhead. A deterministic protocol for
the completion restricts to one for the original matrix with the same cost. -/

namespace LogRank.UniversalCompletion

open Matrix
open LogRank.FieldIndependent
universe w

theorem universal_completion {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : Type*) [Field K] [CharZero K] (M : Matrix X Y ℤ) (hM : Binary M) :
    let r := (M.map (Int.castRingHom K)).rank
    ∃ s : Finset Y, ∃ N : Matrix ((s ⊕ s) ⊕ X) ((s ⊕ s) ⊕ Y) ℤ,
      Binary N ∧ N.submatrix Sum.inr Sum.inr = M ∧
      (N.submatrix Sum.inl Sum.inl).det = 1 ∧ r ≤ s.card ∧
      2 * s.card ≤ 4 * r * ((r + 7).log2 + 1) ∧
      ∀ (F : Type w) [Field F], (N.map (Int.castRingHom F)).rank = 2 * s.card := by
  obtain ⟨s, hsize, P, Q, hP, hQ, hfactor⟩ :=
    SignedDecomposition.signed_factorization K M hM
  let C := M.submatrix id (fun k : s ↦ k.val)
  refine ⟨s, completion C P Q M, binary_completion (fun i k ↦ hM i k) hP hQ hM,
    original_block _ _ _ _, ?_, ?_, ?_, ?_⟩
  · exact pivot_det
  · let cast := Int.castRingHom K
    have e : M.map cast = C.map cast * (P.map cast - Q.map cast) := by
      change M = C * (P - Q) at hfactor
      rw [hfactor]
      ext i j
      simp [cast, Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply]
    change (M.map cast).rank ≤ _
    rw [e]
    simpa using (rank_mul_le_left (C.map cast) (P.map cast - Q.map cast)).trans
      (rank_le_card_width _)
  · have hc := SignedDecomposition.near_linear_size hsize
    nlinarith
  · intro F _
    simpa using rank_every_field F C P Q M hfactor

private theorem two_mul_le_pow (s : ℕ) : 2 * s ≤ 2 ^ s := by
  induction s with
  | zero => decide
  | succ s h =>
    cases s with
    | zero => decide
    | succ t =>
      rw [pow_succ 2 (t+1)]
      omega

/-- With reduced inputs, the row and column dimensions of the completion are
at most 2^(s+1), whereas the cube of full rank-2s profiles has size 2^(2s). -/
theorem sparse_dimensions {X Y S K : Type*} [Fintype X] [Fintype Y] [Fintype S] [Field K]
    (A : Matrix X Y K) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hX : Function.Injective A.row) (hY : Function.Injective A.col)
    (hs : A.rank ≤ Fintype.card S) :
    Fintype.card ((S ⊕ S) ⊕ X) ≤ 2 ^ (Fintype.card S + 1) ∧
      Fintype.card ((S ⊕ S) ⊕ Y) ≤ 2 ^ (Fintype.card S + 1) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hx := (ProfileProtocol.card_rows hA hX).trans h
  have hy := (ProfileProtocol.card_columns hA hY).trans h
  have hd := two_mul_le_pow (Fintype.card S)
  simp only [Fintype.card_sum, pow_succ]
  omega

/-- Public deterministic binary communication trees, with an integer output at each leaf. -/
inductive Protocol (X Y : Type*) where
  | leaf (value : ℤ)
  | alice (query : X → Bool) (yes no : Protocol X Y)
  | bob (query : Y → Bool) (yes no : Protocol X Y)

namespace Protocol
variable {X Y X' Y' : Type*}

def eval : Protocol X Y → X → Y → ℤ
  | .leaf z, _, _ => z
  | .alice q yes no, x, y => if q x then yes.eval x y else no.eval x y
  | .bob q yes no, x, y => if q y then yes.eval x y else no.eval x y

def cost : Protocol X Y → ℕ
  | .leaf _ => 0
  | .alice _ l r | .bob _ l r => max l.cost r.cost + 1

def restrict (f : X' → X) (g : Y' → Y) : Protocol X Y → Protocol X' Y'
  | .leaf z => .leaf z
  | .alice q l r => .alice (q ∘ f) (l.restrict f g) (r.restrict f g)
  | .bob q l r => .bob (q ∘ g) (l.restrict f g) (r.restrict f g)

theorem cost_restrict (f : X' → X) (g : Y' → Y) (p : Protocol X Y) :
    (p.restrict f g).cost = p.cost := by
  induction p <;> simp_all [restrict, cost]

theorem eval_restrict (f : X' → X) (g : Y' → Y) (p : Protocol X Y) (x : X') (y : Y') :
    (p.restrict f g).eval x y = p.eval (f x) (g y) := by
  induction p <;> simp_all [restrict, eval, Function.comp_apply]

theorem submatrix_protocol (M : Matrix X Y ℤ) (f : X' → X) (g : Y' → Y)
    (p : Protocol X Y) (hp : ∀ x y, p.eval x y = M x y) :
    ∃ q : Protocol X' Y', q.cost = p.cost ∧ ∀ x y, q.eval x y = M.submatrix f g x y := by
  exact ⟨p.restrict f g, cost_restrict _ _ _, fun x y ↦ (eval_restrict _ _ _ _ _).trans (hp _ _)⟩

end Protocol
end LogRank.UniversalCompletion
