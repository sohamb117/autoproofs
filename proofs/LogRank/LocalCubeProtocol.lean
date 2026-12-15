import proofs.LogRank.SparseBooleanDictionary
import proofs.LogRank.CubeSliceInverse

/-! Density is tested in a different cube for each column: only the
coordinates with nonzero coefficients in that column enter the test. -/

namespace LogRank.LocalCubeProtocol

open Matrix Finset SparseBooleanDictionary CubeSliceCount UniversalCompletion

noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype I]

/-- In a column supported on D the observed Boolean words occupy
at most two middle layers of the D-dimensional cube. -/
theorem projection_bound (C : X → I → Bool) (w : I → ℝ) (a b : ℝ)
    (allowed : ∀ x, value w (C x) = a ∨ value w (C x) = b) :
    (projected C (active w)).card ≤ 2*(active w).card.choose ((active w).card/2) := by
  classical
  let D := active w
  let v (i : D) := w i.val
  have full : support v = univ := by
    ext i
    exact iff_of_true ((mem_active v i).mpr ((mem_active w _).mp i.property)) (mem_univ _)
  have val (x : X) : value v (fun i : D ↦ C x i.val) = value w (C x) := by
    unfold value
    change (∑ i : D, if C x i.val then w i.val else 0) = _
    rw [Finset.sum_coe_sort D (fun i ↦ if C x i then w i else 0)]
    apply sum_subset (subset_univ D)
    intro i _ hi
    have zi : w i = 0 := by simpa [D] using hi
    simp [zi]
  have count := two_levels v a b (projected C D) (by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    rw [val]
    exact allowed x)
  simpa only [full,card_univ,Fintype.card_coe,Nat.sub_self,pow_zero,one_mul] using count

/-- Support size from relative density on that support, with no test on
any coordinate outside it. -/
theorem support_bound (C : X → I → Bool) (w : I → ℝ) (a b : ℝ) (H : ℕ)
    (allowed : ∀ x, value w (C x) = a ∨ value w (C x) = b)
    (dense : 2^(active w).card ≤ H*(projected C (active w)).card) :
    3*(active w).card+2 ≤ 8*H^2 := by
  apply CubeSliceInverse.inverse_strong
  have h := Nat.mul_le_mul_left H (projection_bound C w a b allowed)
  exact dense.trans (by simpa only [Nat.mul_assoc] using h)

def width (H : ℕ) := (8*H^2-2)/3

/-- A binary matrix whose columns have dense projections onto their own
coefficient supports admits a one-way column-name protocol with one output bit. -/
theorem protocol [Fintype Y] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (C : X → I → Bool) (a : Y → I → ℝ)
    (rep : ∀ x y, (M x y : ℝ) = value (a y) (C x)) (H : ℕ)
    (dense : ∀ y, 2^(active (a y)).card ≤ H*(projected C (active (a y))).card) :
    ∃ p : Protocol X Y, p.cost ≤ width H*(Nat.clog 2 (Fintype.card I+1)+1)+1 ∧
      ∀ x y, p.eval x y = M x y := by
  classical
  apply SparseBooleanDictionary.protocol M binary C a rep
  intro y
  have bound := support_bound C (a y) 0 1 H (fun x ↦ by
    rw [←rep]
    rcases binary x y with h|h <;> simp [h]) (dense y)
  unfold width
  omega

/-- Choosing an actual column basis makes the alphabet size equal to
ordinary real Boolean rank. The coefficient-support density is the only
additional assumption. -/
theorem basis_protocol [Fintype Y] (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (H : ℕ) :
    ∃ (f : Fin (M.map (Int.castRingHom ℝ)).rank → Y)
      (a : Y → Fin (M.map (Int.castRingHom ℝ)).rank → ℝ),
      (∀ x y, (M x y : ℝ) = value (a y) (fun i ↦ decide (M x (f i)=1))) ∧
      ((∀ y, 2^(active (a y)).card ≤ H*
        (projected (fun x i ↦ decide (M x (f i)=1)) (active (a y))).card) →
        ∃ p : Protocol X Y, p.cost ≤ width H*
          (Nat.clog 2 ((M.map (Int.castRingHom ℝ)).rank+1)+1)+1 ∧ ∀ x y, p.eval x y=M x y) := by
  classical
  obtain ⟨f,a,rep⟩ := SparseBooleanDictionary.basis M binary
  have representation (x : X) (y : Y) :
      (M x y : ℝ) = value (a y) (fun i ↦ decide (M x (f i)=1)) := by
    simpa only [value,decide_eq_true_eq] using rep x y
  refine ⟨f,a,representation,fun dense ↦ ?_⟩
  simpa only [Fintype.card_fin] using protocol M binary _ a representation H dense

end
end LogRank.LocalCubeProtocol
