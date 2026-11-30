import proofs.LogRank.AffineLineDensity
import proofs.LogRank.DenseRankRepresentatives

/-! Removing duplicate affine masks retains at least half of all inputs
on each side. The reduced Boolean matrix retains full rank in every
field and its dense rectangles satisfy the same estimate up to a factor
of four in the inverse density. -/

namespace LogRank.AffineLineTwinFree

open Matrix AffineLineMatrix RankCutProtocol

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem rich_unique (A : Finset (Line F)) (v w : Word F A)
    (eqn : selected A v=selected A w) (rich : 2≤(selected A v).card) : v=w := by
  obtain ⟨l,b⟩ := v
  obtain ⟨k,c⟩ := w
  have same : l=k := by
    apply Subtype.ext
    by_contra ne
    have sub : selected A (l,b) ⊆ support l.val ∩ support k.val :=
      Finset.subset_inter (selected_subset _ _) (eqn ▸ selected_subset _ _)
    have bound := (Finset.card_le_card sub).trans (inter_card_le_one _ _ ne)
    omega
  subst k
  apply congrArg (Prod.mk l)
  funext i
  have h := Finset.ext_iff.mp eqn ((slots A l) i)
  simpa [selected,LineCubeSpan.points] using h

private def flip (A : Finset (Line F)) (v : Word F A) : Word F A := (v.1,fun i ↦ !(v.2 i))

omit [Field F] [Fintype F] [DecidableEq F] in
private theorem flip_flip (A : Finset (Line F)) (v : Word F A) : flip A (flip A v)=v := by
  rcases v with ⟨l,b⟩
  simp [flip]

omit [DecidableEq F] in
private theorem flip_sum (A : Finset (Line F)) (v : Word F A) :
    (selected A v).card+(selected A (flip A v)).card=Fintype.card F := by
  simpa [selected,LineCubeSpan.points,flip,Bool.not_eq_true] using
    (Finset.filter_card_add_filter_neg_card_eq_card (s:=(Finset.univ : Finset F)) (fun i ↦ v.2 i=true))

private theorem rich_half (A : Finset (Line F)) (m : 3≤Fintype.card F)
    (P : Finset (Word F A)) (rep : Word F A→P) (ok : ∀ r,selected A (rep r).val=selected A r) :
    Fintype.card (Word F A)≤2*P.card := by
  classical
  let all := (Finset.univ : Finset (Word F A))
  let keep := all.filter (fun r ↦ 2≤(selected A r).card)
  let rest := all.filter (fun r ↦ ¬2≤(selected A r).card)
  have flipped : rest.card≤keep.card := by
    apply Finset.card_le_card_of_injOn (flip A)
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have sum := flip_sum A r
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    · intro r _ t _ h
      simpa only [flip_flip] using congrArg (flip A) h
  have actual : keep ⊆ P := by
    intro r hr
    have eqn := rich_unique A r (rep r).val (ok r).symm (Finset.mem_filter.mp hr).2
    exact eqn ▸ (rep r).property
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s:=all) (fun r ↦ 2≤(selected A r).card)
  change keep.card+rest.card=all.card at total
  have bound := Finset.card_le_card actual
  rw [show all.card=Fintype.card (Word F A) from Finset.card_univ] at total
  omega

/-- Representatives are actual input words, with one word per selected
point set. Positive singleton tests in the other family distinguish
different selected point sets. -/
structure Representatives (A B : Finset (Line F)) where
  rows : Finset (Word F A)
  cols : Finset (Word F B)
  row : Word F A → rows
  col : Word F B → cols
  row_ok : ∀ x,selected A (row x).val=selected A x
  col_ok : ∀ y,selected B (col y).val=selected B y
  row_unique : Function.Injective (fun r : rows ↦ selected A r.val)
  col_unique : Function.Injective (fun c : cols ↦ selected B c.val)

theorem choose (A B : Finset (Line F)) : Nonempty (Representatives A B) := by
  obtain ⟨P,r,ri,rr⟩ := DenseRankRepresentatives.representatives (selected A)
  obtain ⟨Q,c,ci,cc⟩ := DenseRankRepresentatives.representatives (selected B)
  exact ⟨⟨P,Q,r,c,rr,cc,ri,ci⟩⟩

variable {A B : Finset (Line F)}

def reduced (R : Representatives A B) := sectionMatrix (matrix A B) R.rows R.cols

theorem sizes (R : Representatives A B) (m : 3≤Fintype.card F) :
    Fintype.card (Word F A)≤2*R.rows.card ∧ Fintype.card (Word F B)≤2*R.cols.card :=
  ⟨rich_half A m R.rows R.row R.row_ok,rich_half B m R.cols R.col R.col_ok⟩

omit [Field F] [Fintype F] in
private theorem singleton_test (T U : Finset (Point F))
    (h : ∀z, (T∩{z}).card=(U∩{z}).card) : T=U := by
  ext z
  have e := h z
  by_cases t : z∈T <;> by_cases u : z∈U <;> simp_all

/-- The reduced matrix has no duplicate rows or columns. -/
theorem twin_free (R : Representatives A B)
    (aCover : ∀ z,∃ l∈A,z∈support l) (bCover : ∀ z,∃ l∈B,z∈support l) :
    Function.Injective (reduced R).row ∧ Function.Injective (reduced R).col := by
  constructor
  · intro r s same
    apply R.row_unique
    apply singleton_test
    intro z
    obtain ⟨y,hy⟩ := singleton_word B z (bCover z)
    have e := congrFun same (R.col y)
    have rep := (R.col_ok y).trans hy
    change (((selected A r.val ∩ selected B (R.col y).val).card : ℕ) : ℤ) =
      (((selected A s.val ∩ selected B (R.col y).val).card : ℕ) : ℤ) at e
    rw [rep] at e
    exact_mod_cast e
  · intro r s same
    apply R.col_unique
    apply singleton_test
    intro z
    obtain ⟨x,hx⟩ := singleton_word A z (aCover z)
    have e := congrFun same (R.row x)
    change (((selected A (R.row x).val ∩ selected B r.val).card : ℕ) : ℤ) =
      (((selected A (R.row x).val ∩ selected B s.val).card : ℕ) : ℤ) at e
    rw [(R.row_ok x).trans hx,Finset.inter_comm {z},Finset.inter_comm {z}] at e
    exact_mod_cast e

/-- Local replacement of the two input labels preserves every entry. -/
theorem restore (R : Representatives A B) (x : Word F A) (y : Word F B) :
    reduced R (R.row x) (R.col y)=matrix A B x y := by
  simp only [reduced,sectionMatrix,Matrix.submatrix_apply,matrix,R.row_ok,R.col_ok]

theorem rank_eq (K : Type*) [Field K] (R : Representatives A B) :
    ((reduced R).map (Int.castRingHom K)).rank=((matrix A B).map (Int.castRingHom K)).rank := by
  apply le_antisymm (IntegerRankReduction.submatrix_le ((matrix A B).map (Int.castRingHom K)) Subtype.val Subtype.val)
  have equal : (((reduced R).map (Int.castRingHom K)).submatrix R.row R.col)=(matrix A B).map (Int.castRingHom K) := by
    ext x y
    exact congrArg (Int.castRingHom K) (restore R x y)
  have low := IntegerRankReduction.submatrix_le ((reduced R).map (Int.castRingHom K)) R.row R.col
  rwa [equal] at low

theorem binary (R : Representatives A B) (disj : Disjoint A B) (r : R.rows) (c : R.cols) :
    reduced R r c=0 ∨ reduced R r c=1 :=
  AffineLineMatrix.binary A B disj r.val c.val

theorem full_rank (K : Type*) [Field K] (R : Representatives A B)
    (aCover : ∀ z,∃ l∈A,z∈support l) (bCover : ∀ z,∃ l∈B,z∈support l) :
    ((reduced R).map (Int.castRingHom K)).rank=(Fintype.card F)^2 :=
  (rank_eq K R).trans (AffineLineMatrix.rank_eq K A B aCover bCover)

private def liftSet {X : Type*} {P : Finset X} (U : Finset P) : Finset X :=
  U.map (Function.Embedding.subtype (·∈P))

private noncomputable def liftEquiv {X : Type*} {P : Finset X} (U : Finset P) : U ≃ liftSet U := by
  let put (i : U) : liftSet U := ⟨i.val.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩
  exact Equiv.ofBijective put ⟨fun i j h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : liftSet U ↦ z.val) h)),by
    intro y
    obtain ⟨a,ha,e⟩ := Finset.mem_map.mp y.property
    exact ⟨⟨a,ha⟩,Subtype.ext e⟩⟩

/-- Every dense rectangle of the matrix of distinct profiles retains
nearly the full rank over every field. -/
theorem rectangle (K : Type*) [Field K] (R : Representatives A B)
    (m : 3≤Fintype.card F) (ra : (Fintype.card F)^2≤3*A.card) (rb : (Fintype.card F)^2≤3*B.card)
    (P : Finset R.rows) (Q : Finset R.cols) (f : ℕ)
    (dense : R.rows.card*R.cols.card≤f*(P.card*Q.card)) :
    (Fintype.card F)^2 ≤ (sectionMatrix ((reduced R).map (Int.castRingHom K)) P Q).rank+(64*f+4)*Fintype.card F := by
  obtain ⟨hp,hq⟩ := sizes R m
  have area := Nat.mul_le_mul hp hq
  have den : Fintype.card (Word F A)*Fintype.card (Word F B)≤(4*f)*((liftSet P).card*(liftSet Q).card) := by
    simp only [liftSet,Finset.card_map]
    calc
      _ ≤ (2*R.rows.card)*(2*R.cols.card) := area
      _ = 4*(R.rows.card*R.cols.card) := by ring
      _ ≤ 4*(f*(P.card*Q.card)) := Nat.mul_le_mul_left _ dense
      _ = _ := by ring
  have est := AffineLineDensity.rectangle K A B (liftSet P) (liftSet Q) (4*f) ra rb den
  let N := sectionMatrix ((matrix A B).map (Int.castRingHom K)) (liftSet P) (liftSet Q)
  have equal : (sectionMatrix ((reduced R).map (Int.castRingHom K)) P Q).rank=N.rank :=
    N.rank_submatrix (liftEquiv P) (liftEquiv Q)
  rw [equal]
  convert est using 1
  ring

end LogRank.AffineLineTwinFree
