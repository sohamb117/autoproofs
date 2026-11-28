import Std

namespace Autoproofs.Fano

local instance {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ x, P x) :=
  decidable_of_iff (∃ x ∈ List.finRange n, P x) (by simp [List.finRange, List.mem_ofFn])

abbrev V := Fin 63

/-- The first seven vertices are points. The next two blocks of 28 are cliques.
Each group of four vertices in a clique carries the same line label. -/
def point (x : V) : Bool := x.val < 7
def side (x : V) : Bool := x.val < 35
def label (x : V) : Nat := ((x.val - 7) / 4) % 7
def incident (p l : Nat) : Bool :=
  let d := (p + 7 - l) % 7
  d == 0 || d == 1 || d == 3

def adj (x y : V) : Bool :=
  if point x then !point y && !incident x.val (label y)
  else if point y then !incident y.val (label x)
  else x != y && side x == side y

def degree (x : V) := (List.finRange 63).countP (adj x)
def maximum (x : V) : Prop := ∀ y, degree y ≤ degree x
def large (x : V) : Prop := 63 < 2 * degree x

def Independent (xs : List V) :=
  xs.Pairwise (fun x y => x ≠ y ∧ adj x y = false)
def Dominates (xs : List V) :=
  ∀ v : V, v ∈ xs ∨ ∃ w ∈ xs, adj v w = true

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem simple : (∀ x : V, adj x x = false) ∧
    (∀ x y : V, adj x y = adj y x) := by decide +kernel

theorem degrees : ∀ x : V, degree x = if point x then 32 else 31 := by decide +kernel

theorem maximum_iff (x : V) : maximum x ↔ point x = true := by
  unfold maximum
  constructor
  · intro h
    have h0 := h 0
    rw [degrees, degrees] at h0
    have hp : point (0 : V) = true := rfl
    rw [hp] at h0
    cases hpx : point x <;> simp_all
  · intro hx y
    rw [degrees, degrees, hx]
    cases point y <;> decide

theorem large_iff (x : V) : large x ↔ point x = true := by
  unfold large
  rw [degrees]
  cases point x <;> decide

/-- Every vertex can be joined to the fixed point 0 in at most three edges. -/
def reachesBase (x : V) : Prop :=
  x = 0 ∨ adj x 0 = true ∨ (∃ y : V, adj x y = true ∧ adj y 0 = true) ∨
    ∃ y z : V, adj x y = true ∧ adj y z = true ∧ adj z 0 = true

instance (x : V) : Decidable (reachesBase x) := by unfold reachesBase; infer_instance
theorem connected : ∀ x, reachesBase x := by decide +kernel

theorem points_edgeless (x y : V) (hx : point x = true) (hy : point y = true) :
    adj x y = false := by simp [adj, hx, hy]

/-- An undominated point for every independent list of one or two vertices. -/
theorem extendPair : ∀ x y : V, adj x y = false →
    ∃ p : Fin 7, let z : V := ⟨p.val, by omega⟩
                 z ≠ x ∧ z ≠ y ∧ adj z x = false ∧ adj z y = false := by decide +kernel

theorem noShortID (xs : List V) (hi : Independent xs) (hd : Dominates xs) :
    3 ≤ xs.length := by
  cases xs with
  | nil => simpa [Dominates] using hd 0
  | cons x tail =>
    cases tail with
    | nil =>
      obtain ⟨p, h⟩ := extendPair x x (simple.1 x)
      let z : V := ⟨p.val, by omega⟩
      have hz := hd z
      simp [z, h.1, h.2.2.1] at hz
    | cons y more =>
      cases more with
      | nil =>
        have hxy := (List.pairwise_cons.mp hi).1 y (by simp)
        obtain ⟨p, h⟩ := extendPair x y hxy.2
        let z : V := ⟨p.val, by omega⟩
        have hz := hd z
        simp [z, h.1, h.2.1, h.2.2.1, h.2.2.2] at hz
      | cons w ws => simp

theorem achievesThree : Independent [1, 7, 39] ∧ Dominates [1, 7, 39] := by
  unfold Independent Dominates
  decide +kernel

theorem outsidePair (x y : V) (hx : point x = false) (hy : point y = false)
    (hne : x ≠ y) (hn : adj x y = false) : side x ≠ side y := by
  intro hs
  simp [adj, hx, hy, hne, hs] at hn

theorem outsideAlpha (xs : List V) (hout : ∀ x ∈ xs, point x = false)
    (hi : Independent xs) : xs.length ≤ 2 := by
  cases xs with
  | nil => simp
  | cons x t =>
    cases t with
    | nil => simp
    | cons y t =>
      cases t with
      | nil => simp
      | cons z zs =>
        have hx := (List.pairwise_cons.mp hi).1
        have hy := (List.pairwise_cons.mp (List.pairwise_cons.mp hi).2).1
        have px := hout x (by simp)
        have py := hout y (by simp)
        have pz := hout z (by simp)
        have xy := hx y (by simp)
        have xz := hx z (by simp)
        have yz := hy z (by simp)
        have a := outsidePair x y px py xy.1 xy.2
        have b := outsidePair x z px pz xz.1 xz.2
        have c := outsidePair y z py pz yz.1 yz.2
        cases ex : side x <;> cases ey : side y <;> cases ez : side z <;> simp_all

theorem achievesTwo : Independent [7,35] ∧ (∀ x ∈ ([7,35] : List V), point x = false) := by
  constructor
  · unfold Independent
    decide
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> rfl

def IsIndepDomNumber (n : Nat) :=
  (∃ xs, Independent xs ∧ Dominates xs ∧ xs.length = n) ∧
  ∀ xs, Independent xs → Dominates xs → n ≤ xs.length

def IsAlphaOutside (P : V → Prop) (n : Nat) :=
  (∃ xs, Independent xs ∧ (∀ x ∈ xs, ¬P x) ∧ xs.length = n) ∧
  ∀ xs, (∀ x ∈ xs, ¬P x) → Independent xs → xs.length ≤ n

theorem independentDominationNumber : IsIndepDomNumber 3 :=
  ⟨⟨_, achievesThree.1, achievesThree.2, rfl⟩, noShortID⟩

theorem alphaOfComplementClass (P : V → Prop) (hP : ∀ x, P x ↔ point x = true) :
    IsAlphaOutside P 2 := by
  constructor
  · refine ⟨_, achievesTwo.1, ?_, rfl⟩
    intro x hx hp
    have h := achievesTwo.2 x hx
    rw [((hP x).mp hp)] at h
    contradiction
  · intro xs hout hi
    apply outsideAlpha xs _ hi
    intro x hx
    cases he : point x
    · rfl
    · exact False.elim (hout x hx ((hP x).mpr he))

/-- These are the exact graph invariants needed for BOTH published inequalities.
An edgeless nonempty induced graph has edge count and maximum degree zero. -/
theorem counterexampleData :
    IsIndepDomNumber 3 ∧ IsAlphaOutside maximum 2 ∧ IsAlphaOutside large 2 ∧
    (∀ x y, maximum x → maximum y → adj x y = false) ∧
    (∀ x y, large x → large y → adj x y = false) := by
  exact ⟨independentDominationNumber, alphaOfComplementClass _ maximum_iff,
    alphaOfComplementClass _ large_iff,
    fun x y hx hy => points_edgeless x y ((maximum_iff x).mp hx) ((maximum_iff y).mp hy),
    fun x y hx hy => points_edgeless x y ((large_iff x).mp hx) ((large_iff y).mp hy)⟩

instance : DecidablePred maximum := fun x =>
  decidable_of_iff (point x = true) (maximum_iff x).symm
instance : DecidablePred large := fun x =>
  decidable_of_iff (point x = true) (large_iff x).symm

def classVertices (P : V → Prop) [DecidablePred P] :=
  (List.finRange 63).filter (fun x => decide (P x))

def inducedDegrees (P : V → Prop) [DecidablePred P] :=
  (classVertices P).map (fun x => (classVertices P).countP (adj x))

def inducedEdgeCount (P : V → Prop) [DecidablePred P] := (inducedDegrees P).sum / 2
def inducedMaximumDegree (P : V → Prop) [DecidablePred P] := (inducedDegrees P).foldl max 0

theorem conjecture_2_3_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside maximum a ∧
      ¬ (i ≤ a + 2 * inducedEdgeCount maximum / 3) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.1, by decide +kernel⟩

theorem conjecture_2_7_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside large a ∧
      ¬ (i ≤ a + 2 * inducedMaximumDegree large / 3) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.2.1, by decide +kernel⟩

/-- The catalogue places the factor 2 outside the floor. The same graph refutes that wording. -/
theorem catalogue_422a_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside maximum a ∧
      ¬ (i ≤ a + 2 * (inducedEdgeCount maximum / 3)) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.1, by decide +kernel⟩

theorem catalogue_422c_false :
    ∃ i a, IsIndepDomNumber i ∧ IsAlphaOutside large a ∧
      ¬ (i ≤ a + 2 * (inducedMaximumDegree large / 3)) := by
  exact ⟨3, 2, independentDominationNumber, counterexampleData.2.2.1, by decide +kernel⟩

end Autoproofs.Fano
