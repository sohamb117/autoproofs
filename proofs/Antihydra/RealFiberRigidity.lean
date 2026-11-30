import proofs.Antihydra.RealFiberCover
import Mathlib.Tactic.LinearCombination

namespace Antihydra.RealFiberRigidity

/-- After a differing first bit, two real continuations of the same
    residual have an odd numerator over the full power of two at every depth. -/
theorem odd_difference {x y : ℕ → ℝ} {a b : ℕ → Bool}
    (start : x 0=y 0) (splitBit : a 0≠b 0)
    (X : ∀ i, 3*x i-2*x (i+1)=((a i).toNat:ℝ))
    (Y : ∀ i, 3*y i-2*y (i+1)=((b i).toNat:ℝ)) (n : ℕ) :
    ∃ k : ℤ, (2:ℝ)^(n+1)*(x (n+1)-y (n+1))=2*k+1 := by
  induction n with
  | zero =>
    have a0 := X 0
    have b0 := Y 0
    cases ha : a 0 <;> cases hb : b 0
    all_goals try exact (splitBit (ha.trans hb.symm)).elim
    · refine ⟨0,?_⟩
      simp only [ha,hb,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one] at a0 b0
      norm_num; linarith
    · refine ⟨-1,?_⟩
      simp only [ha,hb,Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one] at a0 b0
      norm_num; linarith
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let d : ℤ := ((b (n+1)).toNat:ℤ)-(a (n+1)).toNat
    have diff : 2*(x (n+1+1)-y (n+1+1))=3*(x (n+1)-y (n+1))+(d:ℝ) := by
      dsimp [d]; push_cast
      linarith only [X (n+1),Y (n+1)]
    refine ⟨3*k+1+2^n*d,?_⟩
    push_cast
    rw [pow_succ (2:ℝ) (n+1)]
    have multiple := congrArg (fun z : ℝ => 2^(n+1)*z) diff
    rw [pow_succ (2:ℝ) n] at multiple h ⊢
    dsimp only at multiple
    linear_combination multiple+3*h

/-- At depth n+1 the difference remains at least 2^(-(n+1)) from
    every integer. This also excludes any later exact resynchronization. -/
theorem lattice_separation {x y : ℕ → ℝ} {a b : ℕ → Bool}
    (start : x 0=y 0) (splitBit : a 0≠b 0)
    (X : ∀ i, 3*x i-2*x (i+1)=((a i).toNat:ℝ))
    (Y : ∀ i, 3*y i-2*y (i+1)=((b i).toNat:ℝ)) (n : ℕ) (z : ℤ) :
    1≤(2:ℝ)^(n+1)*|x (n+1)-y (n+1)-z| := by
  obtain ⟨k,h⟩ := odd_difference start splitBit X Y n
  let m : ℤ := 2*k+1-2^(n+1)*z
  have odd : m≠0 := by
    have even : 2∣(2:ℤ)^(n+1)*z := by
      rw [pow_succ]; exact ⟨(2:ℤ)^n*z,by ring⟩
    dsimp [m]; omega
  have bound : (1:ℤ)≤|m| := by
    rcases le_or_gt 0 m with nonneg|neg
    · rw [abs_of_nonneg nonneg]; omega
    · rw [abs_of_neg neg]; omega
  have e : (2:ℝ)^(n+1)*(x (n+1)-y (n+1)-z)=(m:ℝ) := by
    dsimp [m]; push_cast; linarith only [h]
  have eq := congrArg abs e
  rw [abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^(n+1))] at eq
  rw [eq]
  exact_mod_cast bound

#print axioms odd_difference
#print axioms lattice_separation

end Antihydra.RealFiberRigidity
