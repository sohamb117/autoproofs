import proofs.Antihydra.QuantitativeWindows
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Antihydra.QuantitativeRounding

/-- The integer bin scales a real exponent by the common mesh denominator
    and rounds upward. -/
noncomputable def bin (d : ℕ) (a : ℝ) : ℤ := ⌈(128*(d:ℝ))*a⌉

noncomputable def meshValue (d : ℕ) (b : ℤ) : ℝ := (b:ℝ)/(128*(d:ℝ))

theorem bin_mono (d : ℕ) : Monotone (bin d) := by
  intro a b hab
  exact Int.ceil_mono (mul_le_mul_of_nonneg_left hab (by positivity))

theorem bin_range {d : ℕ} {a : ℝ} (lo : -9 ≤ a) (hi : a ≤ 0) :
    -(1152*(d:ℤ)) ≤ bin d a ∧ bin d a ≤ 0 := by
  have lo' := bin_mono d lo
  have hi' := bin_mono d hi
  have bot : bin d (-9) = -(1152*(d:ℤ)) := by
    unfold bin
    have e : (128*(d:ℝ))*(-9) = ((-(1152*(d:ℤ)) : ℤ):ℝ) := by push_cast; ring
    rw [e, Int.ceil_intCast]
  simpa [bot,show bin d 0 = 0 by simp [bin]] using And.intro lo' hi'

theorem mesh_bounds {d : ℕ} (hd : 0 < d) (a : ℝ) :
    a ≤ meshValue d (bin d a) ∧ meshValue d (bin d a) < a+1/(128*(d:ℝ)) := by
  have pos : 0 < 128*(d:ℝ) := by positivity
  unfold meshValue bin
  constructor
  · apply (le_div_iff₀ pos).2
    simpa [mul_comm] using Int.le_ceil ((128*(d:ℝ))*a)
  · apply (div_lt_iff₀ pos).2
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    simpa [mul_comm] using Int.ceil_lt_add_one ((128*(d:ℝ))*a)

abbrev Index (d : ℕ) := Fin 3 × Fin d

/-- U depends solely on the grid bins, even when different windows
    yield the same grid bins. -/
noncomputable def meshSum {d : ℕ} (q : Index d → ℤ) : ℝ := ∑ i, meshValue d (q i)

noncomputable def exponent {d : ℕ} (q : Index d → ℤ) (i : Index d) : ℝ :=
  (((d:ℝ)+1/32)/(-meshSum q))*meshValue d (q i)

/-- Rounding all 3d inputs spends at most 3/128 of the available slack. -/
theorem meshSum_lt {d : ℕ} (hd : 0 < d) (a : Index d → ℝ)
    (small : (∑ i, a i) ≤ -(d:ℝ)-1/16) :
    meshSum (fun i => bin d (a i)) < -(d:ℝ)-1/32 := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have error : (3*(d:ℝ))*(1/(128*(d:ℝ))) = 3/128 := by
    field_simp; ring
  have up := Finset.sum_le_sum (s := Finset.univ) (f := fun i => meshValue d (bin d (a i)))
    (g := fun i => a i+1/(128*(d:ℝ))) (fun i _ => (mesh_bounds hd (a i)).2.le)
  rw [Finset.sum_add_distrib] at up
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, error] at up
  unfold meshSum
  linarith

/-- Each rounded profile produces one fixed exponent system for Corollary
    1.3. Its entries dominate the inputs, are nonpositive, and have
    exactly the required total. -/
theorem exponent_spec {d : ℕ} (hd : 0 < d) (a : Index d → ℝ)
    (nonpos : ∀ i, a i ≤ 0) (small : (∑ i, a i) ≤ -(d:ℝ)-1/16) :
    let q := fun i => bin d (a i)
    (∀ i, a i ≤ exponent q i ∧ exponent q i ≤ 0) ∧
      (∑ i, exponent q i) = -(d:ℝ)-1/32 := by
  let q := fun i => bin d (a i)
  have hq : meshSum q < -(d:ℝ)-1/32 := meshSum_lt hd a small
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < -meshSum q := by linarith
  let c := ((d:ℝ)+1/32)/(-meshSum q)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c ≤ 1 := by dsimp [c]; rw [div_le_one hp]; linarith
  change (∀ i, a i ≤ exponent q i ∧ exponent q i ≤ 0) ∧ _
  constructor
  · intro i
    have qb : q i ≤ 0 := by
      have le := bin_mono d (nonpos i)
      simpa [q,show bin d 0 = 0 by simp [bin]] using le
    have qm : meshValue d (q i) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast qb) (by positivity)
    change a i ≤ c*meshValue d (q i) ∧ c*meshValue d (q i) ≤ 0
    exact ⟨(mesh_bounds hd (a i)).1.trans (by simpa using mul_le_mul_of_nonpos_right hc' qm),
      mul_nonpos_of_nonneg_of_nonpos hc qm⟩
  · change (∑ i, c*meshValue d (q i)) = _
    rw [← Finset.mul_sum]
    change (((d:ℝ)+1/32)/(-meshSum q)) * meshSum q = _
    have hn : meshSum q ≠ 0 := by linarith
    field_simp [hn]
    ring

/-- Sort the r pure-unit coordinates at each place by a fixed permutation.
    Index zero is the special form and is unrestricted by the sorting rule. -/
abbrev OrderedProfile (r : ℕ) (order : Fin 3 → Equiv.Perm (Fin r)) :=
  {q : Index (r+1) → ℤ //
    (∀ i, -(1152*((r+1:ℕ):ℤ)) ≤ q i ∧ q i ≤ 0) ∧
    ∀ v, Monotone (fun j => q (v, (order v j).succ))}

/-- The input exponents place every window in the finite ordered-profile type. -/
noncomputable def roundedProfile {r : ℕ} (order : Fin 3 → Equiv.Perm (Fin r))
    (a : Index (r+1) → ℝ) (h : ∀ i, -9 ≤ a i ∧ a i ≤ 0)
    (sorted : ∀ v, Monotone (fun j => a (v, (order v j).succ))) : OrderedProfile r order :=
  ⟨fun i => bin (r+1) (a i),fun i => bin_range (h i).1 (h i).2,
    fun v => (bin_mono (r+1)).comp (sorted v)⟩

private def label (d : ℕ) (z : ℤ) (h : -(1152*(d:ℤ)) ≤ z ∧ z ≤ 0) :
    Fin (1152*d+1) :=
  ⟨(z+1152*(d:ℤ)).toNat,by
    have hi := h.2
    have cast : ((1152*d:ℕ):ℤ) = 1152*(d:ℤ) := by push_cast; rfl
    omega⟩

private theorem label_inj {d : ℕ} {u v : ℤ} (hu hv) (e : label d u hu = label d v hv) :
    u = v := by
  have h := congrArg Fin.val e
  change (u+1152*(d:ℤ)).toNat = (v+1152*(d:ℤ)).toNat at h
  have := hu.1
  have := hv.1
  omega

private abbrev Codes (r : ℕ) :=
  Fin 3 → Fin (1152*(r+1)+1) ×
    {f : Fin r → Fin (1152*(r+1)+1) // Monotone f}

private def encode {r : ℕ} (order : Fin 3 → Equiv.Perm (Fin r))
    (q : OrderedProfile r order) : Codes r := fun v =>
  (label _ (q.val (v,0)) (q.property.1 _),
   ⟨fun j => label _ (q.val (v,(order v j).succ)) (q.property.1 _),by
     intro i j hij
     change (q.val (v,(order v i).succ)+1152*((r+1:ℕ):ℤ)).toNat ≤
       (q.val (v,(order v j).succ)+1152*((r+1:ℕ):ℤ)).toNat
     exact Int.toNat_le_toNat (add_le_add_right (q.property.2 v hij) _)⟩)

private theorem encode_injective {r : ℕ} (order : Fin 3 → Equiv.Perm (Fin r)) :
    Function.Injective (encode order) := by
  intro q q' he
  apply Subtype.ext
  funext i
  obtain ⟨v,i⟩ := i
  have h := congrFun he v
  refine Fin.cases ?_ (fun j => ?_) i
  · exact label_inj (q.property.1 _) (q'.property.1 _) (congrArg Prod.fst h)
  · let t := (order v).symm j
    have hp := congrArg (fun p : Fin (1152*(r+1)+1) ×
      {f : Fin r → Fin (1152*(r+1)+1) // Monotone f} => p.2.val t) h
    have e := label_inj (q.property.1 _) (q'.property.1 _) hp
    change q.val (v,(order v t).succ) = q'.val (v,(order v t).succ) at e
    simpa [t] using e

noncomputable instance {r : ℕ} {order : Fin 3 → Equiv.Perm (Fin r)} :
    Fintype (OrderedProfile r order) := by
  classical
  exact Fintype.ofInjective (encode order) (encode_injective order)

/-- The three-place count includes all three unconstrained entries at index
    zero, as well as the three monotone pure-coordinate lists. -/
theorem orderedProfile_count (r : ℕ) (order : Fin 3 → Equiv.Perm (Fin r)) :
    Nat.card (OrderedProfile r order) ≤ 2^(4000*(r+1)) := by
  classical
  let d := r+1
  let M := 1152*d
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hsmall : M+1 ≤ 2^(12*d) := by
    have p : d ≤ 2^d := Nat.lt_two_pow_self.le
    calc M+1 ≤ 2048*(2^d) := by dsimp [M]; omega
         _ = 2^(11+d) := by rw [pow_add 2 11 d]; norm_num
         _ ≤ 2^(12*d) := Nat.pow_le_pow_right (by decide) (by omega)
  have htail := QuantitativeWindows.monotone_profiles r M
  have h := Nat.card_le_card_of_injective (encode order) (encode_injective order)
  change Nat.card (OrderedProfile r order) ≤ Nat.card (Fin 3 →
    Fin (M+1) × {f : Fin r → Fin (M+1) // Monotone f}) at h
  rw [Nat.card_fun,Nat.card_prod] at h
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at h htail
  rw [Nat.card_eq_fintype_card]
  apply h.trans
  calc
    _ ≤ (2^(12*d)*2^(M+r+1))^3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hsmall htail) _
    _ = 2^((12*d+(M+r+1))*3) := by rw [pow_mul 2 (12*d+(M+r+1)) 3, pow_add 2 (12*d) (M+r+1)]
    _ ≤ 2^(4000*(r+1)) := Nat.pow_le_pow_right (by decide) (by dsimp [M,d]; omega)

#print axioms bin_range
#print axioms bin_mono
#print axioms exponent_spec
#print axioms orderedProfile_count

end Antihydra.QuantitativeRounding
