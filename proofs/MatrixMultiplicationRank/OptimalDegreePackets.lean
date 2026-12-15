import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Coordinate degrees isolate the leading summands of an exact tensor identity.
A fixed nonzero shift of order greater than three cannot act through three
successive nonzero matrix entries at a vertex with three basis vectors. -/
namespace OptimalDegreePackets

open scoped BigOperators

section Support

/-- A simple tensor supported in three prescribed arrow degrees has their
ordered triple as its coordinate degree wherever its coefficient is nonzero. -/
theorem simple_support {R I J K G : Type*} [Semiring R]
    (a : I → R) (b : J → R) (c : K → R)
    (x : I → G) (y : J → G) (z : K → G) (u v w : G)
    (ha : ∀ i, a i ≠ 0 → x i = u) (hb : ∀ j, b j ≠ 0 → y j = v)
    (hc : ∀ k, c k ≠ 0 → z k = w)
    (i : I) (j : J) (k : K) (h : a i * b j * c k ≠ 0) :
    (x i, y j, z k) = (u, v, w) := by
  rw [ha i (by intro h'; simp [h'] at h), hb j (by intro h'; simp [h'] at h),
      hc k (by intro h'; simp [h'] at h)]

/-- A coordinatewise zero sum of homogeneous tensors vanishes separately in
each degree. The degree can itself be any tuple of arrow degrees. -/
theorem packet_zero {R L I G : Type*} [AddCommMonoid R] [DecidableEq G]
    (s : Finset L) (tag : L → G) (deg : I → G) (T : L → I → R)
    (support : ∀ l ∈ s, ∀ i, T l i ≠ 0 → tag l = deg i)
    (total : ∀ i, ∑ l ∈ s, T l i = 0) (d : G) (i : I) :
    ∑ l ∈ s.filter (fun l => tag l = d), T l i = 0 := by
  classical
  by_cases hi : deg i = d
  · rw [← total i]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l hl hout
    by_contra hn
    exact hout (Finset.mem_filter.mpr ⟨hl, (support l hl i hn).trans hi⟩)
  · apply Finset.sum_eq_zero
    intro l hl
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hl
    by_contra hn
    exact hi ((support l hm i hn).symm.trans hd)

/-- A packet of two distinct labels consists of equal binary tensors. -/
theorem pair_equal {L I : Type*} [DecidableEq L] (u v : L) (hne : u ≠ v)
    (T : L → I → ZMod 2) (h : ∀ i, ∑ l ∈ ({u,v} : Finset L), T l i = 0) :
    T u = T v := by
  funext i
  have e : T u i + T v i = 0 := by simpa [hne] using h i
  exact (eq_neg_of_add_eq_zero_left e).trans (ZMod.neg_eq_self_mod_two _)

/-- A nonzero summand in a coordinatewise zero packet has a second label. -/
theorem partner {R L I : Type*} [AddCommMonoid R] (s : Finset L)
    (T : L → I → R) (zeroSum : ∀ i, ∑ l ∈ s, T l i = 0)
    (u : L) (hu : u ∈ s) (hne : ∃ i, T u i ≠ 0) :
    ∃ v ∈ s, u ≠ v := by
  classical
  by_contra! h
  have hs : s = {u} := Finset.ext fun l => by
    rw [Finset.mem_singleton]
    exact ⟨fun hl => (h l hl).symm, fun e => e ▸ hu⟩
  obtain ⟨i, hi⟩ := hne
  exact hi (by simpa [hs] using zeroSum i)

/-- Four labels in at least two degrees, with no singleton degree, split
into two pairs. This conclusion counts the packet of every label. -/
theorem four_pairs {G : Type*} [DecidableEq G] (tag : Fin 4 → G)
    (split : ∃ a b, tag a ≠ tag b)
    (mates : ∀ a, ∃ b, a ≠ b ∧ tag b = tag a) (i : Fin 4) :
    (Finset.univ.filter fun j => tag j = tag i).card = 2 := by
  classical
  obtain ⟨j, hij, hj⟩ := mates i
  have hsame : 1 < (Finset.univ.filter fun j => tag j = tag i).card :=
    Finset.one_lt_card_iff.mpr ⟨i, j, by simp, by simp [hj], hij⟩
  obtain ⟨a, b, hab⟩ := split
  obtain ⟨k, hk⟩ : ∃ k, tag k ≠ tag i := by
    by_contra! hall
    exact hab ((hall a).trans (hall b).symm)
  obtain ⟨l, hkl, hl⟩ := mates k
  have hother : 1 < (Finset.univ.filter fun j => ¬tag j = tag i).card :=
    Finset.one_lt_card_iff.mpr ⟨k, l, by simp [hk], by simp [hl,hk], hkl⟩
  have hh := Finset.filter_card_add_filter_neg_card_eq_card
    (s := Finset.univ) (fun j => tag j = tag i)
  simp only [Finset.card_univ,Fintype.card_fin] at hh
  omega

end Support

section Products

variable {R G I J K : Type*} [Semiring R] [AddCommGroup G]

/-- Every nonzero entry shifts the grade of its source to that of its target. -/
def Homogeneous (src : J → G) (dst : I → G) (d : G) (m : Matrix I J R) : Prop :=
  ∀ i j, m i j ≠ 0 → dst i = src j + d

theorem homogeneous_mul [Fintype J] {src : K → G} {mid : J → G} {dst : I → G}
    {d e : G} {m : Matrix I J R} {n : Matrix J K R}
    (hm : Homogeneous mid dst d m) (hn : Homogeneous src mid e n) :
    Homogeneous src dst (e+d) (m*n) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hm i k (by intro h'; simp [h'] at hk), hn k j (by intro h'; simp [h'] at hk),
      add_assoc]

/-- For any three matrices with the same shift the product vanishes when its
first four multiples are distinct. The three matrices may have different labels. -/
theorem triple_zero (grade : Fin 3 → G) {d : G}
    (distinct : Function.Injective (fun t : Fin 4 => t.val • d))
    {m n p : Matrix (Fin 3) (Fin 3) R} (hm : Homogeneous grade grade d m)
    (hn : Homogeneous grade grade d n) (hp : Homogeneous grade grade d p) :
    m*n*p = 0 := by
  ext i j
  change (m*n*p) i j = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro l _
  by_contra hx
  have hs := hp k j (by intro t; simp [t] at hx)
  have ht := hn l k (by intro t; simp [t] at hx)
  have hu := hm i l (by intro t; simp [t] at hx)
  let path : Fin 4 → Fin 3 := ![j,k,l,i]
  have hv (t : Fin 4) : grade (path t) = grade j + t.val • d := by
    fin_cases t <;> simp [path, hs, ht, hu, succ_nsmul, add_assoc]
  have inj : Function.Injective path := by
    intro a b hab
    apply distinct
    apply add_left_cancel (G := G) (a := grade j)
    rw [← hv, ← hv, hab]
  have bad := Fintype.card_le_of_injective path inj
  simp only [Fintype.card_fin] at bad
  omega

end Products

#print axioms simple_support
#print axioms packet_zero
#print axioms pair_equal
#print axioms partner
#print axioms four_pairs
#print axioms homogeneous_mul
#print axioms triple_zero

end OptimalDegreePackets
