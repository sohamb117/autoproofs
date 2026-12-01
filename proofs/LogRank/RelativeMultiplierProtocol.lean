import proofs.LogRank.AlmostMultiplierProtocol
import proofs.LogRank.RelativeRankBudget

/-! Defect rank may increase with the number of independent exact
paired columns. The same observable test applies on either side. -/

namespace LogRank.RelativeMultiplierProtocol

open Finset Matrix RankCutProtocol UniversalCompletion MultiplicativeFoldProtocol
open MultiplicativeFoldRank

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

def Certificate (M : Matrix X Y K) (w k : ℕ) : Prop :=
  ∃ (tag : X→Bool) (v : Bool→K) (p : Y→Y) (n : ℕ) (c e : Fin n→Y),
    v false≠v true ∧ (∀ x i,M x (e i)=v (tag x)*M x (c i)) ∧
    0<(paired M c e).rank-(base M c).rank ∧
    (AlmostMultiplierRank.defect M tag v p).rank≤w+(k-1)*((paired M c e).rank-(base M c).rank)

omit [Fintype X] [Fintype Y] in
theorem row (A : Matrix X Y K) (P : Finset X) (Q : Finset Y) (w k : ℕ) (positive : 0<k)
    (data : Certificate (sectionMatrix A P Q) w k) :
    RelativeRankBudget.Row (fun L S ↦ (sectionMatrix A L S).rank) w k P Q := by
  classical
  let M := sectionMatrix A P Q
  obtain ⟨t,v,p,n,c,e,diff,matched,gpos,defect⟩ := data
  let tag (x:X) := if h:x∈P then t ⟨x,h⟩ else false
  let S (b:Bool) := MultiplicativeFoldProtocol.side P tag b
  let f (b:Bool) (x:S b) : P := ⟨x.val,(mem_filter.mp x.property).1⟩
  have single (b:Bool) (x:S b) : t (f b x)=b := by
    have eqn := (mem_filter.mp x.property).2
    simpa only [tag,dif_pos (mem_filter.mp x.property).1,f] using eqn
  let gain := (paired M c e).rank-(base M c).rank
  let r (b:Bool) := (M.submatrix (f b) id).rank
  have both (b:Bool) : r b+gain≤M.rank := by
    have lost := rank_drop_map M (fun x ↦ v (t x)) c e matched (v b) (f b) (fun x ↦ congrArg v (single b x))
    have mono := IntegerRankReduction.submatrix_le M (f b) id
    dsimp only [gain,r]
    omega
  have pos : 0<gain := gpos
  have left := both false
  have right := both true
  refine ⟨tag,show r false<M.rank by omega,show r true<M.rank by omega,?_⟩
  exact RelativeRankBudget.gap_of_gain w k M.rank (r false) (r true) _ gain positive
    (AlmostMultiplierRank.rank_sum_le M t v p diff (f false) (f true) (single false) (single true))
    (by omega) defect

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w k d c : ℕ)
    (positive : 0<k) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),w+1<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ Certificate (sectionMatrix (signMatrix M) P Q) w k ∨
        Certificate (sectionMatrix (signMatrix M) P Q).transpose w k) :
    ∃ p : Protocol X Y,p.cost≤4*(k*d+max c (w+3))+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let ρ (P : Finset X) (Q : Finset Y) := (sectionMatrix A P Q).rank
  apply RelativeRankBudget.protocol M ρ w k (max c (w+3)) d positive
  · intro P Q low
    apply SignedRankTerminal.cheap M binary P Q
    change (sectionMatrix A P Q).rank≤w+1 at low
    exact (Nat.add_le_add_right low 2).trans (Nat.le_max_right ..)
  · intro P Q hard
    rcases localData P Q hard with done|rows|cols
    · obtain ⟨p,cost,ok⟩ := done
      exact Or.inl ⟨p,cost.trans (Nat.le_max_left ..),ok⟩
    · exact Or.inr (Or.inl (row A P Q w k positive rows))
    · obtain ⟨tag,l,h,add⟩ := row A.transpose Q P w k positive cols
      refine Or.inr (Or.inr ⟨tag,?_,?_,?_⟩)
      · change (sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag false)).transpose.rank<
          (sectionMatrix A P Q).transpose.rank at l
        simpa only [Matrix.rank_transpose] using l
      · change (sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag true)).transpose.rank<
          (sectionMatrix A P Q).transpose.rank at h
        simpa only [Matrix.rank_transpose] using h
      · let s (b:Bool) := sectionMatrix A P (MultiplicativeFoldProtocol.side Q tag b)
        change min (s false).transpose.rank (s true).transpose.rank≤
          w+k*((sectionMatrix A P Q).transpose.rank-max (s false).transpose.rank (s true).transpose.rank) at add
        simpa only [Matrix.rank_transpose] using add
  · apply max_le (Nat.one_le_two_pow)
    exact (Nat.sub_le ..).trans ((IntegerRankReduction.submatrix_le A _ _).trans ((sign_rank M binary).trans top))

end LogRank.RelativeMultiplierProtocol
