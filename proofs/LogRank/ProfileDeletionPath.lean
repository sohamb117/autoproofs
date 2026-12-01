import proofs.LogRank.BatchMassProtocol

/-! A bounded batch of row profiles can be removed in one round even
when arbitrarily many row labels realize each profile. Both parties may
remove batches in the same round, measuring profiles on the initial
rectangle. -/

namespace LogRank.ProfileDeletionPath

open Finset Matrix RankCutProtocol BatchMassProtocol UniversalCompletion

private theorem stage {X I : Type*} [DecidableEq X] [DecidableEq I]
    (f : X → I) (P H : Finset X) (keep : H⊆P) (t m : ℕ)
    (cap : ((P \ H).image f).card≤(t+1)*m) :
    ∃ A⊆P, H⊆A ∧ ((P \ A).image f).card≤m ∧ ((A \ H).image f).card≤t*m := by
  let C := (P \ H).image f
  obtain ⟨E,sub,size⟩ := exists_subset_card_eq (s:=C) (Nat.sub_le C.card (t*m))
  let A := P.filter (fun x ↦ x∈H ∨ f x∉E)
  refine ⟨A,filter_subset _ _,fun x hx ↦ mem_filter.mpr ⟨keep hx,Or.inl hx⟩,?_,?_⟩
  · have inside : (P \ A).image f ⊆ E := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨xp,xa⟩ := mem_sdiff.mp hx
      by_contra h
      exact xa (mem_filter.mpr ⟨xp,Or.inr h⟩)
    have bound := card_le_card inside
    rw [size] at bound
    change C.card≤(t+1)*m at cap
    rw [Nat.succ_mul] at cap
    omega
  · have remaining : (A \ H).image f ⊆ C \ E := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨xa,xh⟩ := mem_sdiff.mp hx
      obtain ⟨xp,alt⟩ := mem_filter.mp xa
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mpr ⟨xp,xh⟩),alt.resolve_left xh⟩
    have bound := card_le_card remaining
    rw [card_sdiff sub,size] at bound
    omega

private theorem works_rows {X Y I : Type*} [DecidableEq I] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (P : Finset X) (Q : Finset Y)
    (f : X→I) (a b : ℕ) (budget : a+1≤b) (cap : (P.image f).card≤2^a)
    (sound : ∀ x∈P,∀ x'∈P,f x=f x'→∀ y∈Q,M x y=M x' y) : Works M P Q b := by
  classical
  let name (x : P) : P.image f := ⟨f x.val,mem_image_of_mem _ x.property⟩
  have seen (v : P.image f) : ∃ x : P,f x.val=v.val := by
    obtain ⟨x,hx,h⟩ := mem_image.mp v.property
    exact ⟨⟨x,hx⟩,h⟩
  let pick (v : P.image f) : P := (seen v).choose
  let reply (v : P.image f) : Protocol P Q :=
    .bob (fun y ↦ decide (M (pick v).val y.val=1)) (.leaf 1) (.leaf 0)
  obtain ⟨p,cost,ev⟩ := XorCoverProtocol.announce a 1 (by simpa only [Fintype.card_coe] using cap)
    name reply (fun _ ↦ le_rfl)
  refine ⟨p,cost.trans budget,?_⟩
  intro x y
  have eqn := sound _ (pick (name x)).property x.val x.property (seen (name x)).choose_spec y.val y.property
  rw [ev]
  rcases binary x.val y.val with h|h <;> simp [reply,Protocol.eval,eqn,h,Matrix.submatrix]

/-- Distinct row codes and column codes may be arbitrary, provided that
equal codes determine the same entries throughout their discarded slab. -/
theorem path_by_codes {X Y I J : Type*} [DecidableEq X] [DecidableEq Y]
    [DecidableEq I] [DecidableEq J] (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (H : Finset X) (U : Finset Y)
    (f : X→I) (g : Y→J) (a t b : ℕ) (budget : a+1≤b)
    (keepRows : H⊆P) (keepCols : U⊆Q)
    (rows : ((P \ H).image f).card≤t*2^a) (cols : ((Q \ U).image g).card≤t*2^a)
    (rowSound : ∀ x∈P \ H,∀ x'∈P \ H,f x=f x'→∀ y∈Q,M x y=M x' y)
    (colSound : ∀ y∈Q \ U,∀ y'∈Q \ U,g y=g y'→∀ x∈P,M x y=M x y') :
    ExitPath M b P Q H U t := by
  induction t generalizing P Q with
  | zero =>
    have rowEmpty : (P \ H).image f=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using rows))
    have colEmpty : (Q \ U).image g=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using cols))
    have rowEq : H=P := Subset.antisymm keepRows (sdiff_eq_empty_iff_subset.mp (by simpa using rowEmpty))
    have colEq : U=Q := Subset.antisymm keepCols (sdiff_eq_empty_iff_subset.mp (by simpa using colEmpty))
    subst P Q
    exact .done H U
  | succ t ih =>
    obtain ⟨A,inP,keepA,fewRows,rowTail⟩ := stage f P H keepRows t (2^a) rows
    obtain ⟨B,inQ,keepB,fewCols,colTail⟩ := stage g Q U keepCols t (2^a) cols
    have rowExit : P \ A ⊆ P \ H := sdiff_subset_sdiff (Subset.refl _) keepA
    have colExit : Q \ B ⊆ Q \ U := sdiff_subset_sdiff (Subset.refl _) keepB
    have rowRest : A \ H ⊆ P \ H := sdiff_subset_sdiff inP (Subset.refl _)
    have colRest : B \ U ⊆ Q \ U := sdiff_subset_sdiff inQ (Subset.refl _)
    refine .cut inP inQ ?_ ?_ (ih A B keepA keepB rowTail colTail ?_ ?_)
    · exact works_rows M binary (P \ A) Q f a b budget fewRows
        (fun x hx x' hx' ↦ rowSound x (rowExit hx) x' (rowExit hx'))
    · obtain ⟨p,cost,ok⟩ := works_rows M.transpose (fun y x ↦ binary x y) (Q \ B) P g a b budget fewCols
        (fun y hy y' hy' ↦ colSound y (colExit hy) y' (colExit hy'))
      exact ⟨ResidueProtocol.swap p,by simpa only [ResidueProtocol.swap_cost] using cost,
        fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ok y x)⟩
    · exact fun x hx x' hx' eqn y hy ↦ rowSound x (rowRest hx) x' (rowRest hx') eqn y (inQ hy)
    · exact fun y hy y' hy' eqn x hx ↦ colSound y (colRest hy) y' (colRest hy') eqn x (inP hx)

def rowProfile {X Y : Type*} (M : Matrix X Y ℤ) (Q : Finset Y) (x : X) : Q→ℤ :=
  fun y ↦ M x y.val

def colProfile {X Y : Type*} (M : Matrix X Y ℤ) (P : Finset X) (y : Y) : P→ℤ :=
  fun x ↦ M x.val y

open scoped Classical in
/-- Discard any prescribed labels carrying at most t times 2^a distinct
row profiles and at most that many distinct column profiles on the
starting rectangle. Duplicate profiles may also occur in the kept core. -/
theorem path {X Y : Type*} [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (P : Finset X) (Q : Finset Y)
    (H : Finset X) (U : Finset Y) (a t b : ℕ) (budget : a+1≤b)
    (keepRows : H⊆P) (keepCols : U⊆Q)
    (rows : ((P \ H).image (rowProfile M Q)).card≤t*2^a)
    (cols : ((Q \ U).image (colProfile M P)).card≤t*2^a) :
    ExitPath M b P Q H U t :=
  path_by_codes M binary P Q H U (rowProfile M Q) (colProfile M P) a t b budget keepRows keepCols rows cols
    (fun _ _ _ _ eqn y hy ↦ congrFun eqn ⟨y,hy⟩)
    (fun _ _ _ _ eqn x hx ↦ congrFun eqn ⟨x,hx⟩)

end LogRank.ProfileDeletionPath
