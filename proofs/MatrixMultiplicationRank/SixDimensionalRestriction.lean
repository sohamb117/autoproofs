import Mathlib.Data.Matrix.Rank

namespace SixDimensionalRestriction

-- Lexicographic bases for the symmetric matrices and exterior powers.
def sym : Array (Nat × Nat) :=
  #[(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

def pairs : Array (Nat × Nat) :=
  #[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

def triples : Array (Nat × Nat × Nat) :=
  #[(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5), (0, 4, 5), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5), (1, 4, 5), (2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5)]

def symEntry (k r c : Nat) : ℤ :=
  if sym[k]! = (r,c) ∨ sym[k]! = (c,r) then 1 else 0

/-- Row (exterior triple, output coordinate), column (exterior pair,
input coordinate) of the second Koszul flattening. -/
def flat (i j : Nat) : ℤ :=
  let (a,b,c) := triples[i/3]!
  let p := pairs[j/3]!
  if p=(b,c) then symEntry a (i%3) (j%3)
  else if p=(a,c) then -symEntry b (i%3) (j%3)
  else if p=(a,b) then symEntry c (i%3) (j%3)
  else 0

def minorRows : Array Nat :=
  #[0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 54, 55, 56]

def inverseRows : Array (List (Nat × ℤ)) := #[
  [(2, 1)],
  [(7, 1)],
  [(10, 1)],
  [(1, -1)],
  [(12, 1)],
  [(14, 1)],
  [(4, -1), (7, 1)],
  [(18, 1)],
  [(21, 1)],
  [(6, -1), (10, 1)],
  [(17, -1), (21, 1)],
  [(20, -1), (24, 1)],
  [(9, -1)],
  [(20, -1)],
  [(23, -1)],
  [(0, 1), (10, -1), (12, 1)],
  [(11, -1), (21, -1), (26, 1)],
  [(13, -1), (20, 1), (24, -1), (28, 1)],
  [(3, 1), (18, 1)],
  [(32, 1)],
  [(35, 1)],
  [(5, 1), (17, -1), (21, 1)],
  [(16, 1), (31, -1), (35, 1)],
  [(19, 1), (34, -1), (38, 1)],
  [(8, 1), (20, -1)],
  [(19, 1), (34, -1)],
  [(22, 1), (37, -1)],
  [(11, 1), (21, 1)],
  [(25, 1), (35, 1)],
  [(19, 1), (27, 1), (34, -1), (38, 1), (40, 1)],
  [(13, 1), (20, -1), (24, 1)],
  [(19, 1), (27, 1), (34, -1), (38, 1)],
  [(29, 1), (37, -1), (44, 1)],
  [(15, 1), (23, -1)],
  [(22, 1), (29, 1), (37, -1)],
  [(43, -1)],
  [(16, 1)],
  [(30, 1)],
  [(39, 1)],
  [(19, 1)],
  [(33, 1)],
  [(41, 1)],
  [(22, 1)],
  [(36, 1)],
  [(42, 1)]
]

def inverseProduct (i j : Fin 45) : ℤ :=
  (inverseRows[i.val]!).foldl (fun z p => z + p.2 * flat (minorRows[p.1]!) j.val) 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
/-- An integer left inverse for the selected 45 rows, checked entrywise. -/
theorem inverse_entries : ∀ i j : Fin 45, inverseProduct i j = if i=j then 1 else 0 := by
  decide

theorem symmetric_three_rows {r : ℕ} (bound : 3 * 45 ≤ 10 * r) : 14 ≤ r := by omega

/-- If a graph is spanned by pairs whose two coordinates are dependent in
the indicated order, then eigenvectors of the graph operator span its domain. -/
theorem eigenvectors_span {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (f : E →ₗ[F] E) (S : Set (E × E))
    (cover : ∀ y, (f y,y) ∈ Submodule.span F S)
    (graph : ∀ p ∈ S, p.1 = f p.2)
    (dependent : ∀ p ∈ S, ∃ c : F, p.1 = c • p.2) :
    Submodule.span F {y | ∃ c : F, f y = c • y} = ⊤ := by
  let U := Submodule.span F {y | ∃ c : F, f y = c • y}
  have le : Submodule.span F S ≤ U.comap (LinearMap.snd F E E) := by
    apply Submodule.span_le.mpr
    intro p hp
    obtain ⟨c,hc⟩ := dependent p hp
    exact Submodule.subset_span ⟨c,(graph p hp).symm.trans hc⟩
  apply top_unique
  intro y _
  exact le (cover y)

#print axioms eigenvectors_span
#print axioms inverse_entries
#print axioms symmetric_three_rows
end SixDimensionalRestriction
