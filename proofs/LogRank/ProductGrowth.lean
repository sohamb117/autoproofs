import proofs.LogRank.HereditaryXorGrowth

/-! Projection bounds for the doubling ratio of a sum of two finite families.
Translations from a family in the kernel preserve every detectable projected
value of the other family. -/

namespace LogRank.ProductGrowth

open scoped Pointwise

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [DecidableEq V] [DecidableEq W]

/-- Choose one representative of each projected value of U. Its sum with v,
together with e(v), recovers the representative and v. -/
theorem projection_count (e : V →+ W) (U G : Finset V) :
    (U.image e).card * G.card ≤ (G.image e).card * (U+G).card := by
  classical
  have chooseRep (z : U.image e) : ∃ u : U, e u.val = z.val := by
    obtain ⟨u,hu,eqn⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨u,hu⟩,eqn⟩
  choose rep hrep using chooseRep
  let pack (p : (U.image e) × G) : (G.image e) × (U+G : Finset V) :=
    (⟨e p.2.val, Finset.mem_image_of_mem _ p.2.property⟩,
      ⟨(rep p.1).val+p.2.val,Finset.add_mem_add (rep p.1).property p.2.property⟩)
  have inj : Function.Injective pack := by
    rintro ⟨z,v⟩ ⟨z',v'⟩ hp
    have ee : e v.val = e v'.val := congrArg (fun p ↦ p.1.val) hp
    have es : (rep z).val+v.val = (rep z').val+v'.val := congrArg (fun p ↦ p.2.val) hp
    have projected := congrArg e es
    simp only [map_add, hrep, ee, add_left_inj] at projected
    have zz : z = z' := Subtype.ext projected
    subst z'
    have vv : v = v' := Subtype.ext (add_left_cancel es)
    rw [vv]
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective pack inj

theorem sumset_upper (F G : Finset V) (t : ℕ) :
    (t • (F+G)).card ≤ (t • F).card * (t • G).card := by
  rw [nsmul_add]
  exact Finset.card_add_le

/-- Only the number of projected noise values at the doubled scale is lost. -/
theorem projected_double_lower_of_nonempty (e : V →+ W) (F G : Finset V) (t : ℕ) (hG : G.Nonempty) :
    (((2*t) • F).image e).card * (t • G).card ≤
      (((2*t) • G).image e).card * ((2*t) • (F+G)).card := by
  have mono := hG.card_nsmul_mono (show t ≤ 2*t by omega)
  rw [nsmul_add]
  exact (Nat.mul_le_mul_left _ mono).trans (projection_count e ((2*t) • F) ((2*t) • G))

theorem projected_double_lower (e : V →+ W) (F G : Finset V) (t : ℕ) (hG : (0:V) ∈ G) :
    (((2*t) • F).image e).card * (t • G).card ≤
      (((2*t) • G).image e).card * ((2*t) • (F+G)).card :=
  projected_double_lower_of_nonempty e F G t ⟨0,hG⟩

/-- Noise in any single fiber of e causes no loss; its common value and
the words of G may all be nonzero. -/
theorem constant_double_lower (e : V →+ W) (F G : Finset V) (t : ℕ) (hG : G.Nonempty)
    (c : W) (hconst : ∀ g ∈ G, e g = c) :
    (((2*t) • F).image e).card * (t • G).card ≤ ((2*t) • (F+G)).card := by
  have eg : G.image e = {c} := by
    ext z
    rw [Finset.mem_singleton]
    constructor
    · intro hz
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
      exact hconst _ hg
    · rintro rfl
      obtain ⟨g,hg⟩ := hG
      exact Finset.mem_image.mpr ⟨g,hg,hconst _ hg⟩
  simpa only [Finset.image_nsmul, eg, Finset.nsmul_singleton, Finset.card_singleton, one_mul] using
    projected_double_lower_of_nonempty e F G t hG

theorem kernel_double_lower (e : V →+ W) (F G : Finset V) (t : ℕ) (hG : (0:V) ∈ G)
    (hker : ∀ g ∈ G, e g = 0) :
    (((2*t) • F).image e).card * (t • G).card ≤ ((2*t) • (F+G)).card :=
  constant_double_lower e F G t ⟨0,hG⟩ 0 hker

/-- If F is large after projection at the doubled scale relative to the
unprojected first scale, the same growth holds for F+G when G is in the kernel. -/
theorem kernel_growth (e : V →+ W) (F G : Finset V) (t : ℕ) (hG : (0:V) ∈ G)
    (hker : ∀ g ∈ G, e g = 0) (B : ℕ) (hB : B*(t • F).card ≤ (((2*t) • F).image e).card) :
    B*(t • (F+G)).card ≤ ((2*t) • (F+G)).card := by
  calc B*(t • (F+G)).card ≤ B*((t • F).card*(t • G).card) := Nat.mul_le_mul_left _ (sumset_upper F G t)
       _ = (B*(t • F).card)*(t • G).card := (mul_assoc ..).symm
       _ ≤ (((2*t) • F).image e).card*(t • G).card := Nat.mul_le_mul_right _ hB
       _ ≤ _ := kernel_double_lower e F G t hG hker

/-- If the noise projects into {0,c} with 2c=0, every sum of noise vectors
also projects into this two-element subgroup. -/
theorem binary_noise_double_lower (e : V →+ W) (F G : Finset V) (t : ℕ) (hG : (0:V) ∈ G)
    (c : W) (hc : c+c=0) (hnoise : ∀ g ∈ G, e g=0 ∨ e g=c) :
    (((2*t) • F).image e).card*(t • G).card ≤ 2*((2*t) • (F+G)).card := by
  have closed (n : ℕ) (x : V) (hx : x ∈ n • G) : e x = 0 ∨ e x = c := by
    induction n generalizing x with
    | zero =>
      have hz : x = 0 := by simpa using hx
      exact Or.inl (hz ▸ e.map_zero)
    | succ n ih =>
      rw [succ_nsmul] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      rw [map_add]
      rcases ih a ha with h|h <;> rcases hnoise b hb with g|g <;> simp [h,g,hc]
  have small : (((2*t) • G).image e).card ≤ 2 := by
    have subset : ((2*t) • G).image e ⊆ ({0,c} : Finset W) := by
      intro z hz
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
      simpa only [Finset.mem_insert,Finset.mem_singleton] using closed (2*t) g hg
    exact (Finset.card_le_card subset).trans ((Finset.card_insert_le _ _).trans (by simp))
  exact (projected_double_lower e F G t hG).trans (Nat.mul_le_mul_right _ small)

/-- The same transfer loses at most a factor of two for binary projected noise. -/
theorem binary_noise_growth (e : V →+ W) (F G : Finset V) (t : ℕ) (hG : (0:V) ∈ G)
    (c : W) (hc : c+c=0) (hnoise : ∀ g ∈ G, e g=0 ∨ e g=c)
    (B : ℕ) (hB : B*(t • F).card ≤ (((2*t) • F).image e).card) :
    B*(t • (F+G)).card ≤ 2*((2*t) • (F+G)).card := by
  calc B*(t • (F+G)).card ≤ B*((t • F).card*(t • G).card) := Nat.mul_le_mul_left _ (sumset_upper F G t)
       _ = (B*(t • F).card)*(t • G).card := (mul_assoc ..).symm
       _ ≤ (((2*t) • F).image e).card*(t • G).card := Nat.mul_le_mul_right _ hB
       _ ≤ _ := binary_noise_double_lower e F G t hG c hc hnoise

end LogRank.ProductGrowth
