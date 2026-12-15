import proofs.LogRank.SymmetricLookup
import proofs.LogRank.ProductGrowth

/-! Transfer of growth from the columns of a selected submatrix to the
columns of its symmetric, zero-padded XOR lookup. -/

namespace LogRank.SymmetricLookup

open Matrix LogRank.XorCoverProtocol
open scoped Pointwise

/-- On the rows (some x, none) the second crossed summand vanishes. The
first summand restricts to the original columns, with an extra zero column.
The paired column family factors as a sum of independent choices. -/
theorem column_growth {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℤ) (A : Finset (Vertex X Y)) (B : Finset X)
    (anchor : ∀ x ∈ B, (some x,none) ∈ A) (t C : ℕ)
    (large : let Q := rows (M.submatrix (Subtype.val : B → X) id).transpose
      C*(Fintype.card Y+1)^t ≤ ((t • insert 0 Q)+(t • insert 0 Q)).card) :
    let P := rows ((pair M).submatrix (Subtype.val : A → Vertex X Y) id).transpose
    C*(t • insert 0 P).card ≤ ((t • insert 0 P)+(t • insert 0 P)).card := by
  classical
  let M₁ := ((pair M).submatrix (Subtype.val : A → Vertex X Y) id).transpose
  let M₀ := (M.submatrix (Subtype.val : B → X) id).transpose
  let P := rows M₁
  let Q := rows M₀
  let f (y : Option Y) : Row A := fun a ↦ rowBits (pad M) a.val.1 y
  let g (x : Option X) : Row A := fun a ↦ rowBits (pad M) x a.val.2
  let F := Finset.univ.image f
  let G := Finset.univ.image g
  have memberF (y : Option Y) : f y ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have memberG (x : Option X) : g x ∈ G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have entry (z : Vertex X Y) : rowBits M₁ z = f z.2 + g z.1 := by
    funext a
    exact pair_bits M a.val z
  have paired : P = F+G := by
    ext v
    constructor
    · intro hv
      obtain ⟨z,rfl⟩ := (mem_rows M₁ _).mp hv
      rw [entry]
      exact Finset.add_mem_add (memberF _) (memberG _)
    · intro hv
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hv
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
      exact (mem_rows M₁ _).mpr ⟨(x,y),entry _⟩
  have f0 : f none = 0 := by funext a; simp [f,rowBits]
  have g0 : g none = 0 := by funext a; simp [g,rowBits]
  have p0 : 0 ∈ P := by
    rw [paired]
    simpa only [f0,g0,zero_add] using Finset.add_mem_add (memberF none) (memberG none)
  let point (b : B) : A := ⟨(some b.val,none),anchor b.val b.property⟩
  let e : Row A →+ Row B :=
    { toFun := fun v b ↦ v (point b)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have eg (v : Row A) (hv : v ∈ G) : e v = 0 := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    funext b
    change rowBits (pad M) x none = 0
    simp [rowBits]
  have eF : F.image e = insert 0 Q := by
    ext v
    constructor
    · intro hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha
      cases y with
      | none => simp [f0]
      | some y => exact Finset.mem_insert_of_mem ((mem_rows M₀ _).mpr ⟨y,rfl⟩)
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl|hq
      · exact Finset.mem_image.mpr ⟨f none,memberF _,by rw [f0,map_zero]⟩
      · obtain ⟨y,rfl⟩ := (mem_rows M₀ _).mp hq
        exact Finset.mem_image.mpr ⟨f (some y),memberF _,rfl⟩
  have cap : F.card ≤ Fintype.card Y+1 := by
    simpa only [Finset.card_univ,Fintype.card_option] using (Finset.card_image_le
      (s := (Finset.univ : Finset (Option Y))) (f := f))
  have first : (t • F).card ≤ (Fintype.card Y+1)^t :=
    Finset.card_nsmul_le.trans (Nat.pow_le_pow_left cap t)
  have projected : C*(t • F).card ≤ (((2*t) • F).image e).card := by
    rw [Finset.image_nsmul, eF, two_mul, add_nsmul]
    exact (Nat.mul_le_mul_left C first).trans large
  have out := ProductGrowth.kernel_growth e F G t (g0 ▸ memberG none) eg C projected
  change C*(t • insert 0 P).card ≤ ((t • insert 0 P)+(t • insert 0 P)).card
  rw [Finset.insert_eq_of_mem p0, paired]
  simpa only [two_mul,add_nsmul] using out

/-- Restricting to the zero-padded anchors on both sides recovers the original
selected rows. Hence their rank lower-bounds the conditioned symmetric rank. -/
theorem anchor_rank_lower {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Type*) [Field K] (M : Matrix X Y ℤ) (hM : ∀ x y, M x y = 0 ∨ M x y = 1)
    (A : Finset (Vertex X Y)) (B : Finset X)
    (anchor : ∀ x ∈ B, (some x,none) ∈ A) :
    ((M.submatrix (Subtype.val : B → X) id).map (Int.castRingHom K)).rank ≤
      (((pair M).submatrix (Subtype.val : A → Vertex X Y) id).map (Int.castRingHom K)).rank := by
  classical
  let F := ((pair M).submatrix (Subtype.val : A → Vertex X Y) id).map (Int.castRingHom K)
  let D := (M.submatrix (Subtype.val : B → X) id).map (Int.castRingHom K)
  let point (x : B) : A := ⟨(some x.val,none),anchor x.val x.property⟩
  let coord (y : Y) : Vertex X Y := (none,some y)
  let L : Matrix B A K := fun x a ↦ if point x = a then 1 else 0
  let R : Matrix (Vertex X Y) Y K := fun z y ↦ if z = coord y then 1 else 0
  have entry (x : B) (y : Y) : F (point x) (coord y) = D x y := by
    rcases hM x.val y with h|h <;>
      simp [F,D,point,coord,Matrix.submatrix,Matrix.map_apply,pair,pad,rowBits,CodedLookup.readBit,h]
  have pick : L*F*R = D := by
    ext x y
    simp [L,R,Matrix.mul_apply,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',entry]
  change D.rank ≤ F.rank
  rw [← pick]
  exact (Matrix.rank_mul_le_left _ R).trans (Matrix.rank_mul_le_right L F)

end LogRank.SymmetricLookup
