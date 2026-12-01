import proofs.LogRank.DensePeelProtocol
import Mathlib.Data.Nat.Log

/-! Remove rows and columns admitting cheap slab protocols. Only the
hard-row by hard-column core continues. Its successive public cuts
form a single path, which can also be compressed into two messages. -/

namespace LogRank.HardCorePeeling

open Finset Matrix RankCutProtocol UniversalCompletion DensePeelProtocol

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- H and K are the hard labels in the two inputs. The other rows and
columns each have a protocol on their full slab. -/
def Cut (M : Matrix X Y ℤ) (c : ℕ) (P : Finset X) (Q : Finset Y)
    (next : Finset X → Finset Y → Prop) : Prop :=
  ∃ H ⊆ P, ∃ K ⊆ Q, Works M (P \ H) Q c ∧ Works M P (Q \ K) c ∧ next H K

def Progress (M : Matrix X Y ℤ) (c : ℕ) (relation : ℕ → ℕ → Prop) : Prop :=
  ∀ P Q, 1 < rk ℝ M P Q → Works M P Q c ∨
    Cut M c P Q (fun H K ↦ relation (rk ℝ M H K) (rk ℝ M P Q))

omit [Fintype X] [Fintype Y] in
/-- Each round adds two one-party tests to the path. The same path also
gives a direct protocol charging at most two bits per round. -/
private theorem schedule (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (c : ℕ) (relation : ℕ → ℕ → Prop) (progress : Progress M c relation) (limit : ℕ → ℕ)
    (base : limit 0≤1) (drop : ∀ d u r, r≤limit (d+1) → relation u r → u≤limit d)
    (d : ℕ) (P : Finset X) (Q : Finset Y) (top : rk ℝ M P Q≤limit d) :
    Works M P Q (2*d+max c 2) ∧ ∃ t≤2*d, Peel M (max c 2) P Q t := by
  classical
  let b := max c 2
  have c_le : c≤b := Nat.le_max_left ..
  have terminal (A : Finset X) (B : Finset Y) (h : Works M A B b) (d : ℕ) :
      Works M A B (2*d+b) ∧ ∃ t≤2*d, Peel M b A B t :=
    ⟨CentroidProtocol.restrict_works M h (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega),
      0,Nat.zero_le _,Peel.stop h⟩
  induction d generalizing P Q with
  | zero =>
    apply terminal
    exact cheap ℝ M binary P Q _ (by dsimp [b]; omega)
  | succ d ih =>
    by_cases low : rk ℝ M P Q≤1
    · apply terminal
      exact cheap ℝ M binary P Q _ (by dsimp [b]; omega)
    rcases progress P Q (by omega) with easy | ⟨H,hH,K,hK,rows,cols,smaller⟩
    · apply terminal
      exact CentroidProtocol.restrict_works M easy (Finset.Subset.refl _) (Finset.Subset.refl _) c_le
    obtain ⟨child,t,tlen,path⟩ := ih H K (drop d _ _ top smaller)
    have answer : Works M P Q (2*d+b+2) := by
      apply RankCutProtocol.split M P H Q K
      intro i j
      cases i <;> cases j
      · exact CentroidProtocol.restrict_works M rows (Finset.Subset.refl _) sdiff_subset (by omega)
      · exact CentroidProtocol.restrict_works M rows (Finset.Subset.refl _) hK (by omega)
      · exact CentroidProtocol.restrict_works M cols hH (Finset.Subset.refl _) (by omega)
      · exact child
    have col : Peel M b H Q (t+1) := Peel.col sdiff_subset
      (CentroidProtocol.restrict_works M cols hH (Finset.Subset.refl _) c_le)
      (by simpa only [sdiff_sdiff_eq_self hK] using path)
    have pair : Peel M b P Q (t+2) := Peel.row sdiff_subset
      (CentroidProtocol.restrict_works M rows (Finset.Subset.refl _) (Finset.Subset.refl _) c_le)
      (by simpa only [sdiff_sdiff_eq_self hH] using col)
    exact ⟨CentroidProtocol.restrict_works M answer (Finset.Subset.refl _) (Finset.Subset.refl _) (by dsimp [b]; omega),
      t+2,by omega,pair⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem full_rank (M : Matrix X Y ℤ) :
    rk ℝ M univ univ = (M.map (Int.castRingHom ℝ)).rank :=
  Matrix.rank_submatrix _ (allEquiv X) (allEquiv Y)

omit [DecidableEq X] [DecidableEq Y] in
private theorem full (M : Matrix X Y ℤ) {b : ℕ} (h : Works M univ univ b) :
    ∃ p : Protocol X Y, p.cost≤b ∧ ∀ x y,p.eval x y=M x y := by
  obtain ⟨p,cost,ok⟩ := h
  let f (x : X) : (univ : Finset X) := ⟨x,mem_univ x⟩
  let g (y : Y) : (univ : Finset Y) := ⟨y,mem_univ y⟩
  exact ⟨p.restrict f g,by simpa only [Protocol.cost_restrict] using cost,
    fun x y ↦ (Protocol.eval_restrict ..).trans (ok (f x) (g y))⟩

omit [Fintype X] [Fintype Y] in
private theorem compress (M : Matrix X Y ℤ) {P : Finset X} {Q : Finset Y} {b d : ℕ}
    (chain : ∃ t≤2*d, Peel M b P Q t) : Works M P Q (2*Nat.clog 2 (2*d+1)+b) := by
  obtain ⟨t,le,step⟩ := chain
  exact compressed step ((Nat.succ_le_succ le).trans (Nat.le_pow_clog (by decide : 1<2) _))

/-- Halving the hard core gives the direct two-bits-per-round protocol. -/
theorem half_protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (c : ℕ) (step : Progress M c (fun u r ↦ 2*u≤r)) :
    ∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 (M.map (Int.castRingHom ℝ)).rank+max c 2 ∧
      ∀ x y,p.eval x y=M x y := by
  let r := (M.map (Int.castRingHom ℝ)).rank
  have all : rk ℝ M univ univ≤2^(Nat.clog 2 r) := (full_rank M).le.trans (Nat.le_pow_clog (by decide : 1<2) r)
  obtain ⟨work,_⟩ := schedule M binary c _ step (fun d ↦ 2^d) (by simp)
    (fun d _ _ h down ↦ by dsimp at h ⊢; rw [pow_succ] at h; omega) _ univ univ all
  exact full M work

/-- The same halving hypothesis admits a compressed bound with
logarithmic dependence on the number of successive core cuts. -/
theorem half_compressed (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (c : ℕ) (step : Progress M c (fun u r ↦ 2*u≤r)) :
    ∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 (2*Nat.clog 2 (M.map (Int.castRingHom ℝ)).rank+1)+max c 2 ∧
      ∀ x y,p.eval x y=M x y := by
  let r := (M.map (Int.castRingHom ℝ)).rank
  have all : rk ℝ M univ univ≤2^(Nat.clog 2 r) := (full_rank M).le.trans (Nat.le_pow_clog (by decide : 1<2) r)
  obtain ⟨_,path⟩ := schedule M binary c _ step (fun d ↦ 2^d) (by simp)
    (fun d _ _ h down ↦ by dsimp at h ⊢; rw [pow_succ] at h; omega) _ univ univ all
  exact full M (compress M path)

/-- Strict rank decrease suffices for logarithmic communication: both
players announce where their labels first leave the nested hard cores. -/
theorem strict_protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (c : ℕ) (step : Progress M c (· < ·)) :
    ∃ p : Protocol X Y,p.cost≤2*Nat.clog 2 (2*((M.map (Int.castRingHom ℝ)).rank-1)+1)+max c 2 ∧
      ∀ x y,p.eval x y=M x y := by
  let r := (M.map (Int.castRingHom ℝ)).rank
  have all : rk ℝ M univ univ ≤ (r-1)+1 := by rw [full_rank]; dsimp [r]; omega
  obtain ⟨_,path⟩ := schedule M binary c _ step (fun d ↦ d+1) (by decide)
    (fun _ _ _ h down ↦ by dsimp at h ⊢; omega) _ univ univ all
  exact full M (compress M path)

end
end LogRank.HardCorePeeling
