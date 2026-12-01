import proofs.LogRank.AdaptiveMomentProtocol
import proofs.LogRank.QuadraticGrowthTradeoff

/-! Binomial restrictions on the ordinary rank of a hard submatrix with
simultaneous degree growth on both sides. -/

namespace LogRank.MomentGrowthCore

open Matrix Finset HigherSignMoments NormalizedSignMoments RankCutProtocol MultiplicativeFoldProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem growth (S : Matrix X Y ℝ) (x₀ : X) (sg : ∀ x y,(S x y)^2=1) (K L : ℕ) (live : 0<L)
    (fast : ∀ i : Fin L,K*(raw S (i.val+1)).rank<(raw S (i.val+1+1)).rank) :
    K^L*S.rank<(raw S (L+1)).rank := by
  have base : (raw S 1).rank=S.rank := (degree_rank S x₀ sg 1).symm.trans (degree_one S x₀ sg)
  have step (j : ℕ) (le : j≤L) : K^j*S.rank≤(raw S (j+1)).rank := by
    induction j with
    | zero => simp only [pow_zero,one_mul,Nat.zero_add,base,le_refl]
    | succ j ih =>
      have down := fast ⟨j,by omega⟩
      rw [pow_succ',Nat.mul_assoc]
      exact (Nat.mul_le_mul_left K (ih (by omega))).trans down.le
  obtain ⟨j,eqn⟩ := Nat.exists_eq_succ_of_ne_zero live.ne'
  have last := fast ⟨j,by omega⟩
  rw [eqn,pow_succ',Nat.mul_assoc]
  exact (Nat.mul_le_mul_left K (step j (by omega))).trans_lt last

/-- Both ranks grow geometrically inside the same symmetric feature space,
so the witnessed ordinary rank must satisfy this exact binomial inequality. -/
theorem obstruction (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (sg : ∀ x y,(S x y)^2=1)
    (K L : ℕ) (live : 0<L) (fast : ∀ i : Fin L,K*(raw S (i.val+1)).rank<(raw S (i.val+1+1)).rank ∧
      K*(raw S.transpose (i.val+1)).rank<(raw S.transpose (i.val+1+1)).rank) :
    2*(K^L*S.rank+1) ≤ (S.rank-1+L).choose (L+1)+S.rank+1 := by
  have left := growth S x₀ sg K L live (fun i ↦ (fast i).1)
  have right := growth S.transpose y₀ (fun y x ↦ sg x y) K L live (fun i ↦ (fast i).2)
  rw [Matrix.rank_transpose] at right
  have cap := ProjectiveMomentTradeoff.bound S x₀ y₀ sg (L+1) (by omega)
  rw [show S.rank-1+(L+1)-1=S.rank-1+L by omega] at cap
  omega

/-- The rectangular obstruction from the adaptive protocol is subject to
both the exact quadratic rank floor and the all-degree binomial bound. -/
theorem hard_section (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (K L c d : ℕ)
    (pos : 0<K) (live : 0<L) (top : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (difficult : ¬∃ p : Protocol X Y,p.cost≤4*(2*(L*(L+K*(L+1))*d)+max c 3)+1 ∧ ∀ x y,p.eval x y=M x y) :
    ∃ P : Finset X,∃ Q : Finset Y,let S := sectionMatrix (signMatrix M) P Q
      ¬Solves M P Q c ∧ 4*K≤S.rank ∧ 2*(K^L*S.rank+1)≤(S.rank-1+L).choose (L+1)+S.rank+1 ∧
      ∀ i : Fin L,K*(raw S (i.val+1)).rank<(raw S (i.val+1+1)).rank ∧
        K*(raw S.transpose (i.val+1)).rank<(raw S.transpose (i.val+1+1)).rank := by
  classical
  obtain ⟨P,Q,hard,no,fast⟩ := AdaptiveMomentProtocol.hard_section M binary K L c d pos top difficult
  let S := sectionMatrix (signMatrix M) P Q
  have sg (x : P) (y : Q) : (S x y)^2=1 := QuadraticColumnProtocol.entry_square M x.val y.val
  obtain ⟨a,i,bits⟩ := MomentRatioStructure.informative S sg hard
  let y₀ := (bits false).choose
  have quad (A : Matrix P Q ℝ) (a₀ : P) (g : ∀ x y,(A x y)^2=1) :
      (raw A 2).rank=(BilinearSignDimension.moments A).rank := (degree_rank A a₀ g 2).symm.trans (degree_two A a₀ g)
  have first := fast ⟨0,live⟩
  change K*(raw S 1).rank<(raw S 2).rank ∧ K*(raw S.transpose 1).rank<(raw S.transpose 2).rank at first
  have sd (y : Q) (x : P) : (S.transpose y x)^2=1 := sg x y
  rw [(degree_rank S a sg 1).symm.trans (degree_one S a sg),quad S a sg,
      (degree_rank S.transpose y₀ sd 1).symm.trans (degree_one S.transpose y₀ sd),
      (degree_rank S.transpose y₀ sd 2).symm.trans (degree_two S.transpose y₀ sd),Matrix.rank_transpose] at first
  exact ⟨P,Q,no,QuadraticGrowthTradeoff.rank_floor S sg K first.1 first.2,obstruction S a y₀ sg K L live fast,fast⟩

end LogRank.MomentGrowthCore
