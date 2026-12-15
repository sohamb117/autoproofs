import proofs.LogRank.DensePeelProtocol
import proofs.LogRank.SignedRankTerminal
import proofs.LogRank.MomentQueryDescent
import proofs.LogRank.MomentRankPowers
import proofs.LogRank.QuadraticDeficitProtocol

/-! A hereditary cheap outcome of actual row- or column-disagreement
tests yields a short deterministic protocol. The sign rank forces
strict progress on the other outcome. The whole chain of tests is
compressed into two announcements and one terminal protocol. -/

namespace LogRank.OneSidedDisagreement

open Finset Matrix UniversalCompletion RankCutProtocol MultiplicativeFoldProtocol
open MomentQueryDescent HigherSignMoments DensePeelProtocol

noncomputable section

variable {X Y : Type*}

/-- The actual columns in Q where the two sign rows have the chosen
disagreement bit. False is agreement and true is disagreement. -/
def fiber (S : Matrix X Y ℝ) (Q : Finset Y) (a i : X) (v : Bool) : Finset Y :=
  Q.filter (fun y ↦ disagreement S a i y=v)

def Informative (S : Matrix X Y ℝ) (Q : Finset Y) (a i : X) : Prop :=
  ∀ v : Bool,∃ y∈Q,disagreement S a i y=v

/-- On binary inputs the sign comparison is the physical test of
whether the two Boolean entries differ. -/
theorem physical (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a i : X) (y : Y) : disagreement (signMatrix M) a i y = decide (M a y≠M i y) := by
  rcases binary a y with h|h <;> rcases binary i y with k|k <;>
    norm_num [disagreement,signMatrix,XorCoverProtocol.signs,XorCoverProtocol.rowBits,XorCoverProtocol.phase,h,k]

private theorem other [DecidableEq Y] (S : Matrix X Y ℝ) (Q : Finset Y) (a i : X) (v : Bool) :
    Q \ fiber S Q a i v=fiber S Q a i (!v) := by
  ext y
  cases v <;> cases h:disagreement S a i y <;> simp [fiber,h]

/-- Each fiber of an informative comparison strictly lowers the
ordinary sign rank. Its opposite fiber supplies a degree-zero witness. -/
theorem rank_drop (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1)
    (P : Finset X) (Q : Finset Y) (a i : P) (v : Bool) (info : Informative S Q a.val i.val) :
    (sectionMatrix S P (fiber S Q a.val i.val v)).rank < (sectionMatrix S P Q).rank := by
  let F := fiber S Q a.val i.val v
  let A := sectionMatrix S P Q
  have sq (x : P) (y : Q) : (A x y)^2=1 := signs x.val y.val
  let f (y : F) : Q := ⟨y.val,(mem_filter.mp y.property).1⟩
  obtain ⟨y,hy,tag⟩ := info (!v)
  let g (_ : Unit) : Q := ⟨y,hy⟩
  have h := raw_query A sq a i v f g 0 (fun z ↦ (mem_filter.mp z.property).2) (fun _ ↦ tag)
  change (raw (A.submatrix id f) 1).rank+(raw (A.submatrix id g) 0).rank≤(raw A 1).rank at h
  rw [MomentRankPowers.degree_one,MomentRankPowers.degree_one] at h
  letI : Nonempty P := ⟨a⟩
  have pos := MomentRankPowers.positive (A.submatrix id g) (fun x z ↦ sq x (g z)) 0
  change (A.submatrix id f).rank<A.rank
  omega

/-- A local terminal or a single b-bit agreement/disagreement outcome
of a pair of actual rows or columns of the rectangle. -/
inductive Local (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (b : ℕ) : Prop where
  | terminal : Works M P Q b → Local M P Q b
  | rows (a i : P) (v : Bool) : Informative (signMatrix M) Q a.val i.val →
      Works M P (fiber (signMatrix M) Q a.val i.val v) b → Local M P Q b
  | cols (a i : Q) (v : Bool) : Informative (signMatrix M).transpose P a.val i.val →
      Works M (fiber (signMatrix M).transpose P a.val i.val v) Q b → Local M P Q b

variable [DecidableEq X] [DecidableEq Y]

/-- The number of labels needed per player is at most the starting
sign rank, or one for a rank-zero rectangle. -/
theorem peel (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (b : ℕ)
    (hereditary : ∀ P Q,1<(sectionMatrix (signMatrix M) P Q).rank → Local M P Q b)
    (P : Finset X) (Q : Finset Y) :
    ∃ t,t+1≤max 1 (sectionMatrix (signMatrix M) P Q).rank ∧ Peel M (max b 3) P Q t := by
  let S := signMatrix M
  have signs : ∀ x y,(S x y)^2=1 := QuadraticColumnProtocol.entry_square M
  change ∃ t,t+1≤max 1 (sectionMatrix S P Q).rank ∧ _
  generalize eqn : (sectionMatrix S P Q).rank=r
  induction r using Nat.strong_induction_on generalizing P Q with
  | h r ih =>
    by_cases small : r≤1
    · refine ⟨0,by omega,.stop ?_⟩
      apply RankCutProtocol.cheap ℝ M binary P Q
      have bd := SignedRankTerminal.raw_le (sectionMatrix M P Q) (fun x y ↦ binary x.val y.val)
      change rk ℝ M P Q≤(sectionMatrix S P Q).rank+1 at bd
      omega
    rcases hereditary P Q (eqn ▸ (by omega : 1<r)) with cheap | ⟨a,i,v,info,cheap⟩ | ⟨a,i,v,info,cheap⟩
    · exact ⟨0,by omega,.stop (CentroidProtocol.restrict_works M cheap (Subset.refl _) (Subset.refl _) (le_max_left ..))⟩
    · let F := fiber S Q a.val i.val v
      have down : (sectionMatrix S P (Q \ F)).rank<r := by
        rw [show Q \ F=fiber S Q a.val i.val (!v) from other ..,←eqn]
        exact rank_drop S signs P Q a i (!v) info
      obtain ⟨t,len,tail⟩ := ih _ down P (Q \ F) rfl
      exact ⟨t+1,by omega,.col (filter_subset _ _) (CentroidProtocol.restrict_works M cheap
        (Subset.refl _) (Subset.refl _) (le_max_left ..)) tail⟩
    · let F := fiber S.transpose P a.val i.val v
      have down : (sectionMatrix S (P \ F) Q).rank<r := by
        rw [show P \ F=fiber S.transpose P a.val i.val (!v) from other ..,←eqn]
        have drop := rank_drop S.transpose (fun y x ↦ signs x y) Q P a i (!v) info
        rw [show sectionMatrix S.transpose Q (fiber S.transpose P a.val i.val (!v)) =
             (sectionMatrix S (fiber S.transpose P a.val i.val (!v)) Q).transpose from rfl,
             show sectionMatrix S.transpose Q P=(sectionMatrix S P Q).transpose from rfl,
             Matrix.rank_transpose,Matrix.rank_transpose] at drop
        exact drop
      obtain ⟨t,len,tail⟩ := ih _ down (P \ F) Q rfl
      exact ⟨t+1,by omega,.row (filter_subset _ _) (CentroidProtocol.restrict_works M cheap
        (Subset.refl _) (Subset.refl _) (le_max_left ..)) tail⟩

variable [Fintype X] [Fintype Y]

/-- A hereditary single cheap disagreement outcome yields two rank-index
messages followed by one terminal computation. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (b : ℕ)
    (hereditary : ∀ P Q,1<(sectionMatrix (signMatrix M) P Q).rank → Local M P Q b) :
    ∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 (max 1 (signMatrix M).rank)+max b 3 ∧
      ∀ x y,p.eval x y=M x y := by
  obtain ⟨t,count,path⟩ := peel M binary b hereditary univ univ
  have top := IntegerRankReduction.submatrix_le (signMatrix M)
    (Subtype.val : ↥(univ : Finset X) → X) (Subtype.val : ↥(univ : Finset Y) → Y)
  have labels := count.trans ((max_le_max_left 1 top).trans (Nat.le_pow_clog (by decide : 1<2) _))
  obtain ⟨p,cost,ev⟩ := SignedRankTerminal.ambient M univ univ _ (compressed path labels)
  exact ⟨p,cost,fun x y ↦ ev x (mem_univ _) y (mem_univ _)⟩

/-- In ordinary real Boolean rank r, the bound is 2 ceil(log₂(r+1))
plus max(b,3). -/
theorem ordinary_protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (b : ℕ)
    (hereditary : ∀ P Q,1<(sectionMatrix (signMatrix M) P Q).rank → Local M P Q b) :
    ∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+max b 3 ∧
      ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,cost,ev⟩ := protocol M binary b hereditary
  have top := max_le (by omega : 1≤(M.map (Int.castRingHom ℝ)).rank+1) (sign_rank M binary)
  exact ⟨p,cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 top)) _),ev⟩

/-- Any violation of the ordinary-rank bound yields a hard rectangle
on which both outcomes of every informative physical test on either
side exceed the terminal budget. -/
theorem obstruction (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (b : ℕ)
    (hard : ¬∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+max b 3 ∧
      ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X,∃ Q : Finset Y,1<(sectionMatrix (signMatrix M) P Q).rank ∧ ¬Works M P Q b ∧
      (∀ a i : P,Informative (signMatrix M) Q a.val i.val → ∀ v,¬Works M P (fiber (signMatrix M) Q a.val i.val v) b) ∧
      (∀ a i : Q,Informative (signMatrix M).transpose P a.val i.val → ∀ v,¬Works M (fiber (signMatrix M).transpose P a.val i.val v) Q b) := by
  classical
  have fail : ¬∀ P Q,1<(sectionMatrix (signMatrix M) P Q).rank → Local M P Q b :=
    fun h ↦ hard (ordinary_protocol M binary b h)
  push_neg at fail
  obtain ⟨P,Q,rank,bad⟩ := fail
  exact ⟨P,Q,rank,fun h ↦ bad (.terminal h),fun a i info v h ↦ bad (.rows a i v info h),
    fun a i info v h ↦ bad (.cols a i v info h)⟩

end
end LogRank.OneSidedDisagreement
