import proofs.LogRank.AlmostMultiplierRank
import proofs.LogRank.RankOverlapBudget
import proofs.LogRank.SignedRankTerminal

/-! A multiplier may fail densely. Low field rank of its defect bounds
the overlap of the child row spaces, and one exact, rank-increasing
set of pairs guarantees a strict drop on both branches. -/

namespace LogRank.AlmostMultiplierProtocol

open Finset Matrix RankCutProtocol UniversalCompletion MultiplicativeFoldProtocol

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

def NearFold (M : Matrix X Y K) (w : ℕ) : Prop :=
  ∃ (tag : X→Bool) (v : Bool→K) (p : Y→Y) (n : ℕ) (c e : Fin n→Y),
    v false≠v true ∧ (AlmostMultiplierRank.defect M tag v p).rank≤w ∧
    (∀ x i,M x (e i)=v (tag x)*M x (c i)) ∧
    (MultiplicativeFoldRank.base M c).rank<(MultiplicativeFoldRank.paired M c e).rank

omit [Fintype X] [Fintype Y] in
theorem row_slack (A : Matrix X Y K) (P : Finset X) (Q : Finset Y) (w : ℕ)
    (data : NearFold (sectionMatrix A P Q) w) :
    RankMassProtocol.RowSlack (fun L S ↦ (sectionMatrix A L S).rank) w P Q := by
  classical
  let M := sectionMatrix A P Q
  obtain ⟨t,v,p,n,c,e,diff,defect,matched,gain⟩ := data
  let tag (x:X) := if h:x∈P then t ⟨x,h⟩ else false
  let S (b:Bool) := MultiplicativeFoldProtocol.side P tag b
  let f (b:Bool) (x:S b) : P := ⟨x.val,(mem_filter.mp x.property).1⟩
  have single (b:Bool) (x:S b) : t (f b x)=b := by
    have eqn := (mem_filter.mp x.property).2
    simpa only [tag,dif_pos (mem_filter.mp x.property).1,f] using eqn
  refine ⟨tag,?_,?_⟩
  · intro b
    have lost := MultiplicativeFoldRank.rank_drop_map M (fun x ↦ v (t x)) c e matched (v b)
      (f b) (fun x ↦ congrArg v (single b x))
    change (M.submatrix (f b) id).rank<M.rank
    change (MultiplicativeFoldRank.base M c).rank<(MultiplicativeFoldRank.paired M c e).rank at gain
    omega
  · exact (AlmostMultiplierRank.rank_sum_le M t v p diff (f false) (f true) (single false) (single true)).trans
      (Nat.add_le_add_left defect _)

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w d c : ℕ)
    (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),w+1<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ NearFold (sectionMatrix (signMatrix M) P Q) w ∨
        NearFold (sectionMatrix (signMatrix M) P Q).transpose w) :
    ∃ p : Protocol X Y,p.cost≤4*(d+max c (w+3))+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let ρ (P : Finset X) (Q : Finset Y) := (sectionMatrix A P Q).rank
  apply RankMassProtocol.of_slack M ρ w (max c (w+3)) d
  · intro P Q low
    apply SignedRankTerminal.cheap M binary P Q
    change (sectionMatrix A P Q).rank≤w+1 at low
    exact (Nat.add_le_add_right low 2).trans (Nat.le_max_right ..)
  · intro P Q hard
    rcases localData P Q hard with done|row|col
    · obtain ⟨p,cost,ok⟩ := done
      exact Or.inl ⟨p,cost.trans (Nat.le_max_left ..),ok⟩
    · exact Or.inr (Or.inl (row_slack A P Q w row))
    · obtain ⟨tag,down,add⟩ := row_slack A.transpose Q P w col
      refine Or.inr (Or.inr ⟨tag,fun b ↦ ?_,?_⟩)
      · have h := down b
        change (sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag b)).transpose.rank<
          (sectionMatrix A P Q).transpose.rank at h
        simpa only [Matrix.rank_transpose] using h
      · change (sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag false)).transpose.rank+
          (sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag true)).transpose.rank≤
          (sectionMatrix A P Q).transpose.rank+w at add
        simpa only [Matrix.rank_transpose] using add
  · apply max_le (Nat.one_le_two_pow) 
    exact (Nat.sub_le ..).trans ((IntegerRankReduction.submatrix_le A _ _).trans ((sign_rank M binary).trans top))

end LogRank.AlmostMultiplierProtocol
