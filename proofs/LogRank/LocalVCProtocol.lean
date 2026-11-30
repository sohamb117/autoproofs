import proofs.LogRank.FieldChoiceProtocol
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds

/-! A crossing with bounded VC dimension on either side admits a short
deterministic protocol measured in the real rank, even on a huge alphabet. -/

namespace LogRank.LocalVCProtocol

open Matrix XorCoverProtocol RankCutProtocol RankWidthDrop

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def support (M : Matrix X Y ℤ) (x : X) : Finset Y := Finset.univ.filter (fun y ↦ M x y=1)
def family (M : Matrix X Y ℤ) : Finset (Finset Y) := Finset.univ.image (support M)

private theorem choose_sum (n v : ℕ) : (∑ k ∈ Finset.range (v+1), n.choose k) ≤ (n+1)^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have cap : n.choose (v+1) ≤ (n+1)^v*n := by
      apply (Nat.choose_le_pow n (v+1)).trans
      rw [pow_succ]
      exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) v)
    rw [Nat.mul_add,Nat.mul_one]
    omega

omit [Fintype Y] in
theorem trace_bound (F : Finset (Finset Y)) (B : Finset Y) (v : ℕ) (hv : F.vcDim ≤ v) :
    (F.image (fun a ↦ B ∩ a)).card ≤ (B.card+1)^v := by
  classical
  let A := F.image (fun a ↦ B ∩ a)
  have dim (s : Finset Y) (hs : s ∈ A.shatterer) : s ⊆ B ∧ s.card ≤ v := by
    have sh := Finset.mem_shatterer.mp hs
    obtain ⟨a,ha,sub⟩ := sh.exists_superset
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    have within := sub.trans Finset.inter_subset_left
    have shF : F.Shatters s := by
      intro z hz
      obtain ⟨a,ha,eqn⟩ := sh hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨t,ht,by simpa only [← Finset.inter_assoc,Finset.inter_eq_left.mpr within] using eqn⟩
    exact ⟨within,shF.card_le_vcDim.trans hv⟩
  have sub : A.shatterer ⊆ (Finset.range (v+1)).biUnion (fun k ↦ B.powersetCard k) := by
    intro s hs
    obtain ⟨inc,sz⟩ := dim s hs
    exact Finset.mem_biUnion.mpr ⟨s.card,Finset.mem_range.mpr (by omega),Finset.mem_powersetCard.mpr ⟨inc,rfl⟩⟩
  calc A.card ≤ A.shatterer.card := A.card_le_card_shatterer
       _ ≤ _ := Finset.card_le_card sub
       _ ≤ ∑ k ∈ Finset.range (v+1), (B.powersetCard k).card := Finset.card_biUnion_le
       _ = ∑ k ∈ Finset.range (v+1), B.card.choose k := by simp only [Finset.card_powersetCard]
       _ ≤ _ := choose_sum B.card v

theorem count (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (v : ℕ) (hv : (family M).vcDim ≤ v) : (rows M).card ≤ ((M.map (Int.castRingHom K)).rank+1)^v := by
  classical
  let D : Matrix X Y Bool := fun x y ↦ decide (M x y=1)
  have cast : (D.transpose.map (ProfileProtocol.bitValue K)) = (M.map (Int.castRingHom K)).transpose := by
    ext y x
    rcases binary x y with h|h <;> simp [D,ProfileProtocol.bitValue,Matrix.transpose_apply,h]
  obtain ⟨basis,decode,correct⟩ := ProfileProtocol.one_way_bits D.transpose K
  let B := Finset.univ.image basis
  have size : B.card ≤ (M.map (Int.castRingHom K)).rank := by
    have h := Finset.card_image_le (s:=Finset.univ) (f:=basis)
    simpa only [Finset.card_univ,Fintype.card_fin,cast,Matrix.rank_transpose] using h
  let A := (family M).image (fun a ↦ B ∩ a)
  let pick (p : rows M) := ((mem_rows _ _).mp p.property).choose
  have picked (p : rows M) : rowBits M (pick p) = p.val := ((mem_rows _ _).mp p.property).choose_spec
  let encode (p : rows M) : A := ⟨B ∩ support M (pick p),
    Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨pick p,Finset.mem_univ _,rfl⟩,rfl⟩⟩
  have inj : Function.Injective encode := by
    intro p q h
    have trace : B ∩ support M (pick p) = B ∩ support M (pick q) := congrArg Subtype.val h
    have bits : (fun k ↦ D (pick p) (basis k)) = (fun k ↦ D (pick q) (basis k)) := by
      funext i
      have hb : basis i ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have iff := Finset.ext_iff.mp trace (basis i)
      simpa [hb,support,D] using (Bool.decide_congr (by simpa [hb,support] using iff))
    apply Subtype.ext
    rw [← picked p,← picked q]
    funext y
    have same := (correct y (pick p)).symm.trans ((congrArg (decode y) bits).trans (correct y (pick q)))
    change decide (M (pick p) y=1) = decide (M (pick q) y=1) at same
    rcases binary (pick p) y with hp|hp <;> rcases binary (pick q) y with hq|hq <;> simp_all [rowBits]
  calc (rows M).card ≤ A.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode inj
       _ ≤ (B.card+1)^v := trace_bound (family M) B v hv
       _ ≤ _ := Nat.pow_le_pow_left (Nat.add_le_add_right size 1) v

variable [DecidableEq X]

def eitherVC (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (v : ℕ) : Prop :=
  (family (sectionMatrix M P Q)).vcDim ≤ v ∨ (family (sectionMatrix M P Q).transpose).vcDim ≤ v

theorem few_of_vc (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (v l : ℕ) (low : eitherVC M P Q v)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) : OneSidedProtocol.Few M P Q (l*v) := by
  let A := sectionMatrix M P Q
  have loc : (A.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l := (Nat.add_le_add_right
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) (Subtype.val : P → X) (Subtype.val : Q → Y)) 1).trans rank
  rcases low with row|col
  · left
    apply (count ℝ A (fun x y ↦ binary x.val y.val) v row).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left loc v
  · right
    have loc' : (A.transpose.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l := by
      change (A.map (Int.castRingHom ℝ)).transpose.rank+1 ≤ _
      simpa only [Matrix.rank_transpose] using loc
    apply (count ℝ A.transpose (fun y x ↦ binary x.val y.val) v col).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left loc' v

/-- A numerical crossing test entirely in terms of ranks and shattering.
No auxiliary communication protocols are supplied by the hypothesis. -/
theorem one_sided (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves=Finset.univ) (w v d l : ℕ)
    (test : ∀ s, T.EdgeCut s →
      (rk K M (rowSide s) (Finset.univ \ colSide s) ≤ w ∧ eitherVC M (Finset.univ \ rowSide s) (colSide s) v) ∨
      (eitherVC M (rowSide s) (Finset.univ \ colSide s) v ∧ rk K M (Finset.univ \ rowSide s) (colSide s) ≤ w))
    (cap : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d)
    (logrank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : UniversalCompletion.Protocol X Y, p.cost ≤ 4*d+max (w+2) (l*v+1) ∧ ∀ x y,p.eval x y=M x y := by
  apply OneSidedProtocol.from_profiles K M binary T cover w (l*v) d _ cap
  intro s e
  rcases test s e with ⟨low,vc⟩|⟨vc,low⟩
  · exact Or.inl ⟨low,few_of_vc M binary _ _ v l vc logrank⟩
  · exact Or.inr ⟨few_of_vc M binary _ _ v l vc logrank,low⟩

/-- Each crossing and each tree edge may choose a side independently.
The latter may also choose a field. -/
theorem changing_fields {I : Type*} [Fintype I] [Nonempty I] (F : I → Type*) [∀ i, Field (F i)]
    (onRows : I → Bool) (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (T : RankWidthTree.Tree (X ⊕ Y)) (cover : T.leaves=Finset.univ) (w v d l : ℕ)
    (at_edge : ∀ s, T.EdgeCut s → ∃ i, FieldChoiceProtocol.splits (F i) (onRows i) M s w)
    (localVC : ∀ s, T.EdgeCut s → eitherVC M (rowSide s) (Finset.univ \ colSide s) v ∧
      eitherVC M (Finset.univ \ rowSide s) (colSide s) v)
    (cap : (M.map (Int.castRingHom ℝ)).rank ≤ w+2^d)
    (logrank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^l) :
    ∃ p : UniversalCompletion.Protocol X Y, p.cost ≤ 4*(Fintype.card I*d)+max (w+2) (l*v+1) ∧
      ∀ x y,p.eval x y=M x y := by
  have cross : CentroidProtocol.Cross M T (l*v+1) := by
    intro s e
    obtain ⟨f,g⟩ := localVC s e
    exact ⟨OneSidedProtocol.few_works M binary _ _ _ (few_of_vc M binary _ _ v l f logrank),
      OneSidedProtocol.few_works M binary _ _ _ (few_of_vc M binary _ _ v l g logrank)⟩
  obtain ⟨p,hp,ev⟩ := FieldChoiceProtocol.protocol F onRows M binary T cover w (l*v+1) (fun _ ↦ d) at_edge cross
    (fun i ↦ (IntegerRankReduction.cast_rank_le M (F i) ℝ).trans cap)
  exact ⟨p,by simpa using hp,ev⟩

end LogRank.LocalVCProtocol
