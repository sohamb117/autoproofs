import proofs.LogRank.MultiplicativeFoldRank
import proofs.LogRank.DensePeelSize
import proofs.LogRank.RankCutProtocol

/-! Query a binary multiplier supplied by either input holder. A
rank gain from adjoining the partner columns becomes a rank loss on
both branches, including very unbalanced branches. -/

namespace LogRank.MultiplicativeFoldProtocol

open Finset Matrix UniversalCompletion RankCutProtocol XorCoverProtocol

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K]

/-- A public row query takes two scalar values. Its partner columns
and base columns are indices of the current matrix. -/
def RowFold (M : Matrix X Y K) (g : ℕ) : Prop :=
  ∃ (n : ℕ) (cols partners : Fin n → Y) (tag : X→Bool) (value : Bool→K),
    (∀ x i,M x (partners i)=value (tag x)*M x (cols i)) ∧
    M.rank≤g*((MultiplicativeFoldRank.paired M cols partners).rank-
      (MultiplicativeFoldRank.base M cols).rank)

/-- Any collection of rows with the same tag has lost the certified
fraction of rank. The restriction map may repeat rows. -/
theorem row_step (M : Matrix X Y K) (g : ℕ) (hg : 0<g) (fold : RowFold M g) :
    ∃ tag : X→Bool,∀ (U : Type u) [Fintype U] (f : U→X) (b : Bool), (∀ i,tag (f i)=b) →
      g*(M.submatrix f id).rank≤(g-1)*M.rank := by
  obtain ⟨n,c,e,tag,val,relation,gain⟩ := fold
  refine ⟨tag,?_⟩
  intro U _ f b constant
  have drop := MultiplicativeFoldRank.rank_drop_map M (fun x ↦ val (tag x)) c e relation (val b) f
    (fun i ↦ congrArg val (constant i))
  let r := M.rank
  let s := (M.submatrix f id).rank
  let k := (MultiplicativeFoldRank.paired M c e).rank-(MultiplicativeFoldRank.base M c).rank
  have mono := IntegerRankReduction.submatrix_le M f id
  have saved : s+k≤r := by dsimp [s,k,r]; omega
  have enough : r≤g*k := gain
  have scaled : g*s+g*k≤g*r := by simpa only [Nat.mul_add] using Nat.mul_le_mul_left g saved
  have eqn : (g-1)*r+r=g*r := by rw [←Nat.succ_mul,show (g-1).succ=g by omega]
  change g*s≤(g-1)*r
  omega

/-- A protocol measured only on a rectangle keeps its original input
types. This lets an empty query branch carry an arbitrary leaf. -/
def Solves (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (b : ℕ) : Prop :=
  ∃ p : Protocol X Y,p.cost≤b ∧ ∀ x∈P,∀ y∈Q,p.eval x y=M x y

def side {U : Type*} (P : Finset U) (tag : U→Bool) (b : Bool) : Finset U := P.filter (fun x ↦ tag x=b)

omit [Fintype X] [Fintype Y] in
private theorem increase (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) {a b : ℕ}
    (h : Solves M P Q a) (le : a≤b) : Solves M P Q b := by
  obtain ⟨p,c,ok⟩ := h
  exact ⟨p,c.trans le,ok⟩

omit [Fintype X] [Fintype Y] in
private theorem row_join (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (tag : X→Bool) (b : ℕ)
    (children : ∀ v,Solves M (side P tag v) Q b) : Solves M P Q (b+1) := by
  obtain ⟨yes,cy,ey⟩ := children true
  obtain ⟨no,cn,en⟩ := children false
  refine ⟨.alice tag yes no,Nat.add_le_add_right (max_le cy cn) _,?_⟩
  intro x hx y hy
  cases h:tag x
  · simpa only [Protocol.eval,h,ite_false,Bool.false_eq_true] using en x (mem_filter.mpr ⟨hx,h⟩) y hy
  · simpa only [Protocol.eval,h,ite_true] using ey x (mem_filter.mpr ⟨hx,h⟩) y hy

omit [Fintype X] [Fintype Y] in
private theorem col_join (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (tag : Y→Bool) (b : ℕ)
    (children : ∀ v,Solves M P (side Q tag v) b) : Solves M P Q (b+1) := by
  obtain ⟨yes,cy,ey⟩ := children true
  obtain ⟨no,cn,en⟩ := children false
  refine ⟨.bob tag yes no,Nat.add_le_add_right (max_le cy cn) _,?_⟩
  intro x hx y hy
  cases h:tag y
  · simpa only [Protocol.eval,h,ite_false,Bool.false_eq_true] using en x hx y (mem_filter.mpr ⟨hy,h⟩)
  · simpa only [Protocol.eval,h,ite_true] using ey x hx y (mem_filter.mpr ⟨hy,h⟩)

omit [Fintype X] [Fintype Y] in
private theorem row_children (A : Matrix X Y K) (P : Finset X) (Q : Finset Y) (g : ℕ) (hg : 0<g)
    (fold : RowFold (sectionMatrix A P Q) g) :
    ∃ tag : X→Bool,∀ b,g*(sectionMatrix A (side P tag b) Q).rank≤(g-1)*(sectionMatrix A P Q).rank := by
  classical
  obtain ⟨localTag,shrinks⟩ := row_step (sectionMatrix A P Q) g hg fold
  let tag (x:X) := if h:x∈P then localTag ⟨x,h⟩ else false
  refine ⟨tag,fun b ↦ ?_⟩
  let L := side P tag b
  let f (x:L) : P := ⟨x.val,(mem_filter.mp x.property).1⟩
  have consistent (x:L) : localTag (f x)=b := by
    have e := (mem_filter.mp x.property).2
    simpa only [tag,dif_pos (mem_filter.mp x.property).1,f] using e
  exact shrinks L f b consistent

/-- The sign matrix has the ordinary meaning +1 for zero and −1 for one. -/
def signMatrix (M : Matrix X Y ℤ) : Matrix X Y ℝ := fun x ↦ signs (rowBits M x)

theorem sign_rank (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    (signMatrix M).rank≤(M.map (Int.castRingHom ℝ)).rank+1 := by
  obtain ⟨W,_,inside,dim⟩ := signed_row_space M binary
  rw [Matrix.rank_eq_finrank_span_row]
  apply (Submodule.finrank_mono (show Submodule.span ℝ (Set.range (signMatrix M).row)≤W from ?_)).trans dim
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact inside ⟨rowBits M x,(mem_rows M _).mpr ⟨x,rfl⟩⟩

theorem zero_terminal (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (c : ℕ)
    (zero : (sectionMatrix (signMatrix M) P Q).rank=0) : Solves M P Q c := by
  classical
  let A := sectionMatrix (signMatrix M) P Q
  change A.rank=0 at zero
  rw [A.rank_eq_finrank_span_row] at zero
  have bottom := Submodule.finrank_eq_zero.mp zero
  refine ⟨.leaf 0,Nat.zero_le _,?_⟩
  intro x hx y hy
  have row : A.row ⟨x,hx⟩∈Submodule.span ℝ (Set.range A.row) := Submodule.subset_span ⟨_,rfl⟩
  rw [bottom,Submodule.mem_bot] at row
  have h := congrFun row (⟨y,hy⟩:Q)
  change phase ((M x y:Bit))=0 at h
  simp only [phase] at h
  split at h <;> norm_num at h

/-- Each positive-rank rectangle may use an inexpensive direct protocol,
a row multiplier, or a column multiplier. Every nonterminal query costs
one bit. The only ranks in the folding conditions concern the sign table. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (g d c : ℕ) (hg : 0<g) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),0<(sectionMatrix (signMatrix M) P Q).rank →
      Solves M P Q c ∨ RowFold (sectionMatrix (signMatrix M) P Q) g ∨
      RowFold (sectionMatrix (signMatrix M) P Q).transpose g) :
    ∃ p : Protocol X Y,p.cost≤g*(d+1)+c ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let A := signMatrix M
  let cap (j : ℕ) := (fun n : ℕ ↦ ((g-1)*n)/g)^[j] (2^d)
  have next (j) : cap (j+1)=((g-1)*cap j)/g := Function.iterate_succ_apply' ..
  have dec (j) : g*cap (j+1)≤(g-1)*cap j := by
    rw [next,Nat.mul_comm]
    exact Nat.div_mul_le_self .. 
  let T := g*(d+1)
  have endCap : cap T=0 := DensePeelSize.vanishes cap g d hg le_rfl dec
  have rec (t j : ℕ) (total : j+t=T) : ∀ P Q,(sectionMatrix A P Q).rank≤cap j → Solves M P Q (t+c) := by
    induction t generalizing j with
    | zero =>
      intro P Q bound
      rw [Nat.add_zero] at total
      rw [total,endCap] at bound
      exact increase M P Q (zero_terminal M P Q c (Nat.eq_zero_of_le_zero bound)) (by omega)
    | succ t ih =>
      intro P Q bound
      by_cases z : (sectionMatrix A P Q).rank=0
      · exact increase M P Q (zero_terminal M P Q c z) (by omega)
      rcases localData P Q (Nat.pos_of_ne_zero z) with done|row|col
      · exact increase M P Q done (by omega)
      all_goals
        have smaller {s : ℕ} (shrink : g*s≤(g-1)*(sectionMatrix A P Q).rank) : s≤cap (j+1) := by
          rw [next,Nat.le_div_iff_mul_le hg,Nat.mul_comm]
          exact shrink.trans (Nat.mul_le_mul_left _ bound)
      · obtain ⟨tag,both⟩ := row_children A P Q g hg row
        exact increase M P Q (row_join M P Q tag (t+c) (fun b ↦
          ih (j+1) (by omega) _ _ (smaller (both b)))) (by omega)
      · have transFold : RowFold (sectionMatrix A.transpose Q P) g := col
        obtain ⟨tag,both⟩ := row_children A.transpose Q P g hg transFold
        apply increase M P Q (col_join M P Q tag (t+c) (fun b ↦ ih (j+1) (by omega) _ _ (smaller ?_))) (by omega)
        have h := both b
        change g*(sectionMatrix A P (side Q tag b)).transpose.rank≤(g-1)*(sectionMatrix A P Q).transpose.rank at h
        simpa only [Matrix.rank_transpose] using h
  obtain ⟨p,cost,ok⟩ := rec T 0 (by omega) univ univ
    ((IntegerRankReduction.submatrix_le A _ _).trans ((sign_rank M binary).trans top))
  exact ⟨p,cost,fun x y ↦ ok x (mem_univ _) y (mem_univ _)⟩

end LogRank.MultiplicativeFoldProtocol
