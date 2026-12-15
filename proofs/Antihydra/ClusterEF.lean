import proofs.Antihydra.ClusterGapArithmetic
import proofs.Antihydra.ClusterGapProfiles

namespace Antihydra.ClusterEF

open Finset QuantitativeRounding QuantitativeEF ClusterPrinciple ClusterGapArithmetic

/-- Qualitative rational specialization of Evertse--Ferretti, Corollary 1.3
    and (1.7). The natural number A bounds the finitely many height intervals
    for one fixed exponent system. The pure coordinate justifies the three-place
    formula for projective height. The three fixed forms are those of localRatio. -/
def VariableExponentTheorem : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ e : Index (k+1) → ℝ,
    (∀ i, e i ≤ 0) → (∑ i, e i) = -((k+1 : ℕ):ℝ)-ε →
    ∃ A : ℕ, ∀ x : Fin (k+1) → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ x 0) →
      (∃ i a b, x i = 2^a*3^b) → 0 < Real.log (projectiveHeight x : ℝ) →
      (∀ i, Real.log (localRatio x i : ℝ) ≤ e i*Real.log (projectiveHeight x : ℝ)) →
      (∃ S : Finset (Fin (k+1)), S.Nonempty ∧ (∑ i ∈ S, x i) = 0) ∨
        projectiveHeight x ≤ (A:ℚ)

/-- Finite-interval form of the rational specialization of Corollary 1.3.
    Each pair records the ends of one of the published height intervals;
    enlarging each interval to its closure preserves the conclusion. -/
def VariableIntervalTheorem : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ e : Index (k+1) → ℝ,
    (∀ i, e i ≤ 0) → (∑ i, e i) = -((k+1 : ℕ):ℝ)-ε →
    ∃ J : Finset (ℝ × ℝ), ∀ x : Fin (k+1) → ℕ, (∀ i, 0 < x i) →
      (∀ i, x i ≤ x 0) → (∃ i a b, x i = 2^a*3^b) →
      0 < Real.log (projectiveHeight x : ℝ) →
      (∀ i, Real.log (localRatio x i : ℝ) ≤ e i*Real.log (projectiveHeight x : ℝ)) →
      (∃ S : Finset (Fin (k+1)), S.Nonempty ∧ (∑ i ∈ S, x i) = 0) ∨
        ∃ I ∈ J, I.1 ≤ (projectiveHeight x : ℝ) ∧ (projectiveHeight x : ℝ) ≤ I.2

theorem bounded_of_intervals (E : VariableIntervalTheorem) : VariableExponentTheorem := by
  classical
  intro k hk ε hε eone e nonpos total
  obtain ⟨J,cover⟩ := E k hk ε hε eone e nonpos total
  let A := ∑ I ∈ J, ⌈I.2⌉₊
  refine ⟨A,?_⟩
  intro x hx hmax hpure hpos hs
  rcases cover x hx hmax hpure hpos hs with exc | ⟨I,hi,_,hu⟩
  · exact Or.inl exc
  · have cap : ⌈I.2⌉₊ ≤ A := Finset.single_le_sum (f := fun I : ℝ × ℝ => ⌈I.2⌉₊) (fun _ _ => Nat.zero_le _) hi
    have bound := hu.trans ((Nat.le_ceil _).trans (by exact_mod_cast cap : (⌈I.2⌉₊ : ℝ) ≤ A))
    apply Or.inr
    exact_mod_cast bound

private theorem score_sum {d m : ℕ} (hm : 0 < m) {H : ℝ} (posH : 0 < H)
    (logPos : 0 < Real.log H) (q : Index d → ℝ) (hq : ∀ i, 0 < q i)
    (saving : (∏ i, q i)^m*H^(m*d+1) ≤ 1) :
    (∑ i, Real.log (q i)/Real.log H) ≤ -(d:ℝ)-1/(m:ℝ) := by
  have prodPos : 0 < ∏ i, q i := Finset.prod_pos (fun i _ => hq i)
  have h := Real.log_le_log (mul_pos (pow_pos prodPos _) (pow_pos posH _)) saving
  rw [Real.log_one,Real.log_mul (pow_pos prodPos _).ne' (pow_pos posH _).ne',
    Real.log_pow,Real.log_pow,Real.log_prod _ q (fun i _ => (hq i).ne')] at h
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  rw [←div_eq_mul_inv,div_le_iff₀ logPos]
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_left mp).mp
  have e : (m:ℝ)*((-(d:ℝ)-1*(m:ℝ)⁻¹)*Real.log H) =
      -(m*d+1 : ℝ)*Real.log H := by
    calc _ = (-(m*d:ℝ)-(m:ℝ)*(m:ℝ)⁻¹)*Real.log H := by ring
         _ = _ := by rw [mul_inv_cancel₀ mp.ne']; ring
  rw [e]
  push_cast at h
  linarith

private abbrev Profiles (d m : ℕ) :=
  {p : ClusterGapProfiles.Profile d m //
    (∑ i, ClusterGapProfiles.exponent p i) = -(d:ℝ)-1/(2*(m:ℝ))}

private noncomputable instance (d m : ℕ) : Fintype (Profiles d m) := by
  classical
  exact Fintype.ofFinite _

/-- Kernel-checked deduction of the uniform positive-coordinate gap from
    the fixed-exponent rational specialization of the published theorem. -/
theorem positiveCoordinateGap_of_EvertseFerretti (E : VariableExponentTheorem) :
    PositiveCoordinateGap := by
  classical
  intro k m hk hm
  let d := k+1
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have mone : (1:ℝ) ≤ m := by exact_mod_cast hm
  have eps : 0 < 1/(2*(m:ℝ)) := by positivity
  have ep1 : 1/(2*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have fixed (p : Profiles d m) := E k hk _ eps ep1 (ClusterGapProfiles.exponent p.val)
    (ClusterGapProfiles.exponent_nonpos p.val) p.property
  choose bound classify using fixed
  let A := 1+∑ p, bound p
  refine ⟨A,?_⟩
  intro B w hB hw pure saving
  let x : Fin (k+1) → ℕ := Fin.cases B w
  have hx (i : Fin (k+1)) : 0 < x i := Fin.cases hB (fun t => (hw t).1) i
  have hmax (i : Fin (k+1)) : x i ≤ x 0 := Fin.cases le_rfl (fun t => (hw t).2) i
  let H := projectiveHeight x
  have hH : 0 < H := height_pos x hx
  have hcap : H ≤ (A:ℚ) := by
    by_cases low : H ≤ 1
    · exact low.trans (by exact_mod_cast (show 1 ≤ A by dsimp [A]; omega))
    have high : 1 < (H:ℝ) := by exact_mod_cast lt_of_not_ge low
    have lh := Real.log_pos high
    let q := fun i : Index d => localRatio x i
    have qpos (i) : 0 < q i := ratio_pos x hx i
    have product_pos : 0 < ∏ i, q i := Finset.prod_pos (fun i _ => qpos i)
    have eq : (∏ i, q i) = rawProduct B w / H^d := ratio_product B w
    have hn : 0 < rawProduct B w := by
      rw [eq] at product_pos
      exact (div_pos_iff_of_pos_right (pow_pos hH d)).mp product_pos
    have sav : (∏ i, q i)^m*H^(m*d+1) ≤ 1 := by
      calc _ = (rawProduct B w)^m*H := by
               rw [eq,div_pow,←pow_mul,pow_succ,Nat.mul_comm m d]
               field_simp
               ring
            _ ≤ (rawProduct B w)^m*(B:ℚ) := mul_le_mul_of_nonneg_left
              (height_le_first x hx) (pow_nonneg hn.le _)
            _ ≤ 1 := saving
    let s := fun i : Index d => Real.log (q i : ℝ)/Real.log (H:ℝ)
    have posR (i) : 0 < (q i : ℝ) := by exact_mod_cast qpos i
    have nonpos (i) : s i ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (posR i).le (by exact_mod_cast ratio_le_one x hx hmax i)) lh.le
    have savR := (Rat.cast_le (K:=ℝ)).2 sav
    push_cast at savR
    have small := score_sum hm (by exact_mod_cast hH) lh (fun i => (q i:ℝ)) posR savR
    obtain ⟨p,dom,tot⟩ := ClusterGapProfiles.profile_exists (Nat.succ_pos k) hm s nonpos small
    let prof : Profiles d m := ⟨p,tot⟩
    have xpure : ∃ i a b, x i = 2^a*3^b := by
      obtain ⟨i,a,b,h⟩ := pure
      exact ⟨i.succ,a,b,h⟩
    have sys := classify prof x hx hmax xpure lh (fun i => (div_le_iff₀ lh).mp (dom i))
    rcases sys with ⟨S,hs,zero⟩ | h
    · exact False.elim ((Finset.sum_pos (fun i _ => hx i) hs).ne' zero)
    · have le : bound prof ≤ ∑ p, bound p :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ prof)
      exact h.trans (by exact_mod_cast (show bound prof ≤ A by dsimp [A]; omega))
  intro i
  have h := (coordinate_bound x hx i.succ).trans
    (mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg _))
  exact_mod_cast h

theorem positiveCoordinateGap_of_intervals (E : VariableIntervalTheorem) :
    PositiveCoordinateGap :=
  positiveCoordinateGap_of_EvertseFerretti (bounded_of_intervals E)

#print axioms positiveCoordinateGap_of_intervals

end Antihydra.ClusterEF
