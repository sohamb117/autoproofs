import proofs.MatrixMultiplicationRank.StructuralDefect

namespace RestrictionCuts

variable {F : Type} [Field F]

/-- The coefficient tensor of multiplication on three rectangular index sets. -/
def Rect {X Y Z T : Type} [Fintype T] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (A : T → X → Y → F) (B : T → Y → Z → F) (C : T → Z → X → F) : Prop :=
  ∀ x y p q r s, (∑ t, A t x y * B t p q * C t r s) =
    if y=p ∧ q=r ∧ s=x then 1 else 0

/-- An ordinary tensor-rank lower bound for the specified rectangular format. -/
def Lower (F X Y Z : Type) [Field F] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (k : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] (A : T → X → Y → F) (B : T → Y → Z → F)
    (C : T → Z → X → F), Rect A B C → k ≤ Fintype.card T

variable {I T X : Type} [DecidableEq I] [DecidableEq X] [Fintype T]

/-- Terms whose two endpoint coefficient matrices are nonzero on this block. -/
noncomputable def active (e : X → I) (A C : T → TensorDefect.M I F) : Finset T := by
  classical
  exact Finset.univ.filter (fun t => (∃ x y, A t (e x) y ≠ 0) ∧ (∃ z w, C t z (e w) ≠ 0))

theorem restrict_active (e : X ↪ I) (A B C : T → TensorDefect.M I F)
    (h : TensorDefect.Formula A B C) :
    Rect (fun t : active e A C => fun x y => A t.1 (e x) y)
      (fun t => B t.1) (fun t z w => C t.1 z (e w)) := by
  classical
  intro x y p q r s
  have vanish (t : T) (hn : t ∉ active e A C) : A t (e x) y * B t p q * C t r (e s)=0 := by
    by_contra ne
    have an : A t (e x) y ≠ 0 := fun ha => ne (by simp [ha])
    have cn : C t r (e s) ≠ 0 := fun hc => ne (by simp [hc])
    exact hn (by simp [active]; exact ⟨⟨x,y,an⟩,⟨r,s,cn⟩⟩)
  change ∑ t : active e A C, A t.1 (e x) y * B t.1 p q * C t.1 r (e s) = _
  rw [Finset.sum_coe_sort (active e A C) (fun t : T => A t (e x) y * B t p q * C t r (e s))]
  rw [Finset.sum_subset (Finset.subset_univ (active e A C)) (fun t _ hn => vanish t hn)]
  simpa using h (e x) y p q r (e s)

theorem active_card (e : X ↪ I) (A B C : T → TensorDefect.M I F)
    (h : TensorDefect.Formula A B C) (k : ℕ) (bound : Lower F X I I k) :
    k ≤ (active e A C).card := by
  have r := bound (active e A C) _ _ _ (restrict_active e A B C h)
  simpa using r

/-- Every term can serve each of two restricted target blocks at most once. The
excess of the two lower bounds over the whole length is paid by terms serving both. -/
theorem two_block_overlap [DecidableEq T] {Y : Type} [DecidableEq Y] (e : X ↪ I) (f : Y ↪ I)
    (A B C : T → TensorDefect.M I F) (h : TensorDefect.Formula A B C)
    (k l : ℕ) (lo : Lower F X I I k) (hi : Lower F Y I I l) :
    k+l ≤ Fintype.card T + ((active e A C) ∩ (active f A C)).card := by
  classical
  have x := active_card e A B C h k lo
  have y := active_card f A B C h l hi
  have add := Finset.card_union_add_card_inter (active e A C) (active f A C)
  have card := Finset.card_le_card (Finset.subset_univ ((active e A C) ∪ (active f A C)))
  rw [Finset.card_univ] at card
  omega

/-- Off the multiplication diagonal, an independently indexed middle factor cannot
cancel against the other middle factors. -/
theorem independent_cross_zero (A B C : T → TensorDefect.M I F)
    (h : TensorDefect.Formula A B C) (deleted : Finset T)
    (ind : LinearIndependent F (fun t : deleted => B t.1))
    (x y r s : I) (different : s ≠ x)
    (outside : ∀ t, t ∉ deleted → A t x y * C t r s = 0) :
    ∀ t, A t x y * C t r s = 0 := by
  classical
  have vanish : ∑ t : deleted, (A t.1 x y * C t.1 r s) • B t.1 = 0 := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul,Matrix.zero_apply]
    rw [Finset.sum_coe_sort deleted (fun t : T => (A t x y * C t r s) * B t p q)]
    rw [Finset.sum_subset (Finset.subset_univ deleted) (fun t _ hn => by rw [outside t hn,zero_mul])]
    calc
      _ = ∑ t, A t x y * B t p q * C t r s := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = 0 := by simpa [different] using h x y p q r s
  intro t
  by_cases ht : t ∈ deleted
  · exact Fintype.linearIndependent_iff.mp ind _ vanish ⟨t,ht⟩
  · exact outside t ht

/-- If all crossing terms are contained in a linearly independent middle-factor list,
the two restricted block bounds add. No simultaneous diagonalization is assumed. -/
theorem independent_separator_bound [DecidableEq T] {Y : Type} [DecidableEq Y]
    (e : X ↪ I) (f : Y ↪ I) (different : ∀ x y, e x ≠ f y)
    (A B C : T → TensorDefect.M I F) (h : TensorDefect.Formula A B C)
    (deleted : Finset T) (ind : LinearIndependent F (fun t : deleted => B t.1))
    (outside : ∀ t, t ∉ deleted → ∀ u j k v, A t (f u) j * C t k (e v) = 0)
    (k l : ℕ) (lo : Lower F X I I k) (hi : Lower F Y I I l) : k+l ≤ Fintype.card T := by
  classical
  have dis : Disjoint (active e A C) (active f A C) := by
    apply Finset.disjoint_left.mpr
    intro t he hf
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
    obtain ⟨u,j,ha⟩ := hf.1
    obtain ⟨k,v,hc⟩ := he.2
    have z := independent_cross_zero A B C h deleted ind (f u) j k (e v)
      (different v u) (fun s hn => outside s hn u j k v) t
    exact (mul_ne_zero ha hc) z
  have bound := two_block_overlap e f A B C h k l lo hi
  simpa [Finset.disjoint_iff_inter_eq_empty.mp dis] using bound

#print axioms independent_separator_bound
#print axioms independent_cross_zero
#print axioms restrict_active
#print axioms two_block_overlap
end RestrictionCuts
