import proofs.LogRank.IntegerRankReduction

/-! A bounded-degree system of prescribed entries always has a low-rank
completion. Color columns so that no row has two prescribed columns of
the same color, and let the completed value depend only on this color. -/

namespace LogRank.SparsePartialCompletion

open Matrix Finset

variable {X Y V : Type*} [Fintype X] [Fintype Y]

/-- Columns with prescribed entries in a given row. -/
def rowDomain (P : Matrix X Y (Option V)) (x : X) : Finset Y :=
  univ.filter (fun y ↦ (P x y).isSome)

/-- Rows with prescribed entries in a given column. -/
def colDomain (P : Matrix X Y (Option V)) (y : Y) : Finset X :=
  univ.filter (fun x ↦ (P x y).isSome)

private theorem greedy {Y : Type*} [Fintype Y] (N : Y → Finset Y) (D : ℕ)
    (bound : ∀ y, (N y).card ≤ D) (symm : ∀ {u v}, u ∈ N v → v ∈ N u) :
    ∃ f : Y → Fin (D+1), ∀ u v, u ≠ v → u ∈ N v → f u ≠ f v := by
  classical
  have localColor (S : Finset Y) : ∃ f : Y → Fin (D+1),
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∈ N v → f u ≠ f v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0,by simp⟩
    | @insert y S hy ih =>
      obtain ⟨f,proper⟩ := ih
      have fresh : ∃ c : Fin (D+1), c ∉ (N y).image f := by
        by_contra! full
        have le := card_le_card (show (univ : Finset (Fin (D+1))) ⊆ (N y).image f from fun c _ ↦ full c)
        have small : ((N y).image f).card ≤ D := card_image_le.trans (bound y)
        simp only [card_univ,Fintype.card_fin] at le
        omega
      obtain ⟨c,hc⟩ := fresh
      refine ⟨fun z ↦ if z=y then c else f z,?_⟩
      intro u hu v hv ne edge
      rcases mem_insert.mp hu with rfl|hu
      · simp [ne.symm]
        intro he
        exact hc (mem_image.mpr ⟨_,symm edge,he.symm⟩)
      · have uy : u ≠ y := fun h ↦ hy (h ▸ hu)
        rcases mem_insert.mp hv with rfl|hv
        · simp [uy]
          intro he
          exact hc (mem_image.mpr ⟨_,edge,he⟩)
        · have vy : v ≠ y := fun h ↦ hy (h ▸ hv)
          simpa [uy,vy] using proper u hu v hv ne edge
  obtain ⟨f,proper⟩ := localColor univ
  exact ⟨f,fun u v ↦ proper u (mem_univ _) v (mem_univ _)⟩

/-- The completion factors through at most c(r−1)+1 column labels, where
r bounds the number of prescriptions per row and c bounds it per column.
The prescribed alphabet is arbitrary. -/
theorem factor [Nonempty V] (P : Matrix X Y (Option V)) (r c : ℕ)
    (rows : ∀ x, (rowDomain P x).card ≤ r) (cols : ∀ y, (colDomain P y).card ≤ c) :
    ∃ (f : Y → Fin (c*(r-1)+1)) (B : Matrix X (Fin (c*(r-1)+1)) V),
      ∀ x y v, P x y = some v → B x (f y) = v := by
  classical
  let N (y : Y) := (colDomain P y).biUnion (fun x ↦ (rowDomain P x).erase y)
  have dom (x : X) (y : Y) : x ∈ colDomain P y ↔ y ∈ rowDomain P x := by
    simp only [colDomain,rowDomain,mem_filter,mem_univ,true_and]
  have edge {u v : Y} : u ∈ N v ↔ u ≠ v ∧ ∃ x, u ∈ rowDomain P x ∧ v ∈ rowDomain P x := by
    constructor
    · intro h
      obtain ⟨x,hx,hu⟩ := mem_biUnion.mp h
      exact ⟨(mem_erase.mp hu).1,x,(mem_erase.mp hu).2,(dom x v).mp hx⟩
    · rintro ⟨ne,x,hu,hv⟩
      exact mem_biUnion.mpr ⟨x,(dom x v).mpr hv,mem_erase.mpr ⟨ne,hu⟩⟩
  have symm {u v : Y} (h : u ∈ N v) : v ∈ N u := by
    obtain ⟨ne,x,hu,hv⟩ := edge.mp h
    exact edge.mpr ⟨ne.symm,x,hv,hu⟩
  have bound (y : Y) : (N y).card ≤ c*(r-1) := calc
    _ ≤ ∑ x ∈ colDomain P y, ((rowDomain P x).erase y).card := card_biUnion_le
    _ ≤ ∑ _x ∈ colDomain P y, (r-1) := sum_le_sum (fun x hx ↦ by
      rw [card_erase_of_mem ((dom x y).mp hx)]
      exact Nat.sub_le_sub_right (rows x) _)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (r-1) (cols y)
  obtain ⟨f,proper⟩ := greedy N _ bound (fun h ↦ symm h)
  let B (x : X) (a : Fin (c*(r-1)+1)) :=
    if h : ∃ y, f y=a ∧ (P x y).isSome then
      (P x h.choose).get (h.choose_spec.2) else Classical.choice ‹Nonempty V›
  refine ⟨f,B,?_⟩
  intro x y v hv
  have ey : ∃ z, f z=f y ∧ (P x z).isSome := ⟨y,rfl,by simp [hv]⟩
  have equal : ey.choose = y := by
    by_contra ne
    apply proper _ _ ne (edge.mpr ⟨ne,x,mem_filter.mpr ⟨mem_univ _,ey.choose_spec.2⟩,
      mem_filter.mpr ⟨mem_univ _,by simp [hv]⟩⟩) ey.choose_spec.1
  have prescribed : P x ey.choose = some v := by rw [equal,hv]
  simp only [B,dif_pos ey]
  exact (Option.eq_some_iff_get_eq.mp prescribed).choose_spec

/-- One Boolean completion works over every field and under every scalar
encoding of the two Boolean values. -/
theorem complete (P : Matrix X Y (Option Bool)) (d : ℕ)
    (rows : ∀ x, (rowDomain P x).card ≤ d) (cols : ∀ y, (colDomain P y).card ≤ d) :
    ∃ M : Matrix X Y Bool, (∀ x y v, P x y = some v → M x y = v) ∧
      ∀ (K : Type) [Field K] (encode : Bool → K), (M.map encode).rank ≤ d*(d-1)+1 := by
  obtain ⟨f,B,ok⟩ := factor P d d rows cols
  refine ⟨B.submatrix id f,ok,?_⟩
  intro K _ encode
  have le := IntegerRankReduction.submatrix_le (B.map encode) id f
  exact le.trans (by simpa using (B.map encode).rank_le_card_width)

end LogRank.SparsePartialCompletion
