import proofs.LogRank.DenseMeasureProtocol
import proofs.LogRank.DenseRankRepresentatives
import proofs.LogRank.OneSidedCutRank

/-! Dense fractional rank drops may occur in different characteristics at
different restrictions. A fixed product of field ranks pays for the changes. -/

namespace LogRank.DenseFieldCorners

open Matrix RankCutProtocol RankWidthDrop UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]

/-- All residual restrictions with rank greater than w in every field
contain a dense Cartesian submatrix with a fractional drop in one field. -/
def Corners (M : Matrix X Y ℤ) (f q w : ℕ) : Prop :=
  ∀ P Q, (∀ i, w < rk (F i) M P Q) →
    ∃ L ⊆ P, ∃ S ⊆ Q, P.card*Q.card ≤ f*(L.card*S.card) ∧
      ∃ i, q*rk (F i) M L S ≤ (q-1)*rk (F i) M P Q

noncomputable def measure (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) :=
  ∏ i, rk (F i) M P Q

private theorem product_drop {J : Type*} [Fintype J] (l p : J → ℕ) (g h : ℕ)
    (mono : ∀ j, l j ≤ p j) (i : J) (drop : g*l i ≤ h*p i) :
    g*(∏ j,l j) ≤ h*(∏ j,p j) := by
  classical
  let S := Finset.univ.erase i
  have part (f : J → ℕ) : (∏ j,f j) = f i*(∏ j ∈ S,f j) :=
    (Finset.mul_prod_erase _ f (Finset.mem_univ i)).symm
  rw [part l,part p,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul drop (Finset.prod_le_prod' (fun j _ ↦ mono j))

theorem slab_drop (q r a b t : ℕ) (pos : 0<q) (sum : a+b ≤ r+t) (low : q*t ≤ (q-1)*r) :
    (2*q)*a ≤ (2*q-1)*r ∨ (2*q)*b ≤ (2*q-1)*r := by
  have scaled := Nat.mul_le_mul_left q sum
  have e1 := Nat.add_mul (q-1) 1 r
  have e2 := Nat.add_mul (2*q-1) 1 r
  rw [Nat.sub_add_cancel pos,one_mul] at e1
  rw [Nat.sub_add_cancel (by omega),one_mul] at e2
  rw [Nat.mul_add,Nat.mul_add] at scaled
  rw [Nat.mul_assoc] at e2
  simp only [Nat.mul_assoc]
  omega

theorem marginals (p l u s f : ℕ) (pp : 0<p) (uu : 0<u) (hl : l≤p) (hs : s≤u)
    (dense : p*u ≤ f*(l*s)) : p ≤ f*l ∧ u ≤ f*s := by
  constructor
  · apply (Nat.mul_le_mul_right_iff uu).mp
    exact dense.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left f (Nat.mul_le_mul_left l hs))
  · apply (Nat.mul_le_mul_left_iff pp).mp
    calc p*u ≤ f*(l*s) := dense
         _ ≤ f*(p*s) := Nat.mul_le_mul_left f (Nat.mul_le_mul_right _ hl)
         _ = p*(f*s) := Nat.mul_left_comm ..

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty I] in
theorem dense_slabs (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w : ℕ) (hq : 0<q) (corner : Corners F M f q w) :
    DenseMeasureProtocol.Shrinks M (measure F M) f (2*q) (w+1) := by
  classical
  intro P Q
  by_cases small : ∃ i, rk (F i) M P Q ≤ w
  · obtain ⟨i,low⟩ := small
    exact Or.inl (cheap (F i) M binary P Q _ (by omega))
  have hard (i : I) : w < rk (F i) M P Q := Nat.lt_of_not_ge (fun h ↦ small ⟨i,h⟩)
  obtain ⟨L,subL,S,subS,dense,i,low⟩ := corner P Q hard
  let R := M.map (Int.castRingHom (F i))
  have nonzero := hard i
  have bound1 : rk (F i) M P Q ≤ P.card := (sectionMatrix R P Q).rank_le_card_height.trans_eq (Fintype.card_coe P)
  have bound2 : rk (F i) M P Q ≤ Q.card := (sectionMatrix R P Q).rank_le_card_width.trans_eq (Fintype.card_coe Q)
  obtain ⟨rowDense,colDense⟩ := marginals _ _ _ _ _ (by omega) (by omega) (Finset.card_le_card subL) (Finset.card_le_card subS) dense
  have slabs := OneSidedCutRank.diagonals R P Q subL (Finset.Subset.refl P) (Finset.Subset.refl Q) subS
  have bound : rk (F i) M L Q + rk (F i) M P S ≤ rk (F i) M P Q+rk (F i) M L S :=
    slabs.trans (Nat.add_le_add_left (Nat.min_le_left ..) _)
  rcases slab_drop _ _ _ _ _ hq bound low with row|col
  · exact Or.inr (Or.inl ⟨L,subL,rowDense,product_drop _ _ _ _ (fun j ↦ rank_mono _ subL Finset.Subset.rfl) i row⟩)
  · exact Or.inr (Or.inr ⟨S,subS,colDense,product_drop _ _ _ _ (fun j ↦ rank_mono _ Finset.Subset.rfl subS) i col⟩)

omit [Nonempty I] in
/-- A separate auxiliary field may bound the number of original input
profiles. The other fields only bound the product of evolving ranks. -/
theorem protocol (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w h : ℕ) (hf : 0<f) (hq : 0<q) (d : I → ℕ)
    (counts : ∀ i, (M.map (Int.castRingHom (F i))).rank ≤ 2^(d i))
    (messages : f*(2*(M.map (Int.castRingHom K)).rank+1)+1 ≤ 2^h)
    (corner : Corners F M f q w) :
    ∃ p : Protocol X Y, p.cost ≤ (2*h)*((2*q)*((∑ i,d i)+1))+(w+1) ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨P,Q,row,col,size,correct⟩ := DenseRankRepresentatives.choose K M binary
  have incl {L P : Finset X} {S Q : Finset Y} (h₁ : L ⊆ P) (h₂ : S ⊆ Q) :
      measure F M L S ≤ measure F M P Q := Finset.prod_le_prod' (fun i _ ↦ rank_mono _ h₁ h₂)
  have zero (L : Finset X) (S : Finset Y) (none : measure F M L S=0) : Works M L S (w+1) := by
    have ex : ∃ i, rk (F i) M L S=0 := by
      by_contra! pos
      have h : 0<measure F M L S := Finset.prod_pos (fun i _ ↦ Nat.pos_of_ne_zero (pos i))
      omega
    obtain ⟨i,h⟩ := ex
    exact cheap (F i) M binary L S _ (by omega)
  have start : measure F M P Q ≤ 2^(∑ i,d i) := by
    apply (Finset.prod_le_prod' (s:=Finset.univ) (fun i _ ↦ (IntegerRankReduction.submatrix_le
      (M.map (Int.castRingHom (F i))) (Subtype.val : P → X) (Subtype.val : Q → Y)).trans (counts i))).trans_eq
    exact Finset.prod_pow_eq_pow_sum ..
  obtain ⟨p,hp,ev⟩ := DenseMeasureProtocol.protocol M (measure F M) f (2*q) (w+1)
    (2*(M.map (Int.castRingHom K)).rank) h (∑ i,d i) hf (by omega) messages
    (fun h₁ h₂ ↦ incl h₁ h₂) zero (dense_slabs F M binary f q w hq corner) P Q size start
  exact ⟨p.restrict row col,by simpa only [Protocol.cost_restrict] using hp,
    fun x y ↦ (Protocol.eval_restrict ..).trans ((ev (row x) (col y)).trans (correct x y))⟩

omit [Nonempty I] in
/-- Uniform real-rank bound. The loss is 1/q, the corner density is 2⁻ᵃ,
and d bounds log₂(r+1). Each restriction may use its own field. -/
theorem real_rank_protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a q w d : ℕ) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corner : Corners F M (2^a) q w) :
    ∃ p : Protocol X Y, p.cost ≤ (2*(a+d+1))*((2*q)*(Fintype.card I*d+1))+(w+1) ∧
      ∀ x y,p.eval x y=M x y := by
  let r := (M.map (Int.castRingHom ℝ)).rank
  have pos : 0 < (2:ℕ)^a := by positivity
  have messages : 2^a*(2*r+1)+1 ≤ 2^(a+d+1) := by
    have step := Nat.mul_le_mul_left ((2:ℕ)^a) (Nat.mul_le_mul_left 2 rank)
    have eqn : 2^(a+d+1) = (2:ℕ)^a * (2*2^d) := by rw [pow_succ,pow_add]; ring
    rw [eqn]
    change 2^a*(2*r+1)+1 ≤ _
    change 2^a*(2*(r+1)) ≤ _ at step
    have plus : (2:ℕ)^a*(2*(r+1)) = 2^a*(2*r+1)+2^a := by ring
    omega
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    protocol F ℝ M binary (2^a) q w (a+d+1) pos hq (fun _ ↦ d)
      (fun i ↦ (IntegerRankReduction.cast_rank_le M (F i) ℝ).trans ((Nat.le_succ _).trans rank)) messages corner

end LogRank.DenseFieldCorners
