import proofs.LogRank.DensePeelSchedule
import proofs.LogRank.CentroidProtocol

/-! Rank-independent protocol from dense one-sided sets that shrink a fixed
integer potential by a constant factor. A single phase sends the first hit
on each side of a public schedule. -/

namespace LogRank.DenseMeasureProtocol

open RankCutProtocol DensePeelSchedule

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Shrinks (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (f g c : ℕ) : Prop :=
  ∀ P Q, Works M P Q c ∨
  (∃ L ⊆ P, P.card ≤ f*L.card ∧ g*μ L Q ≤ (g-1)*μ P Q) ∨
  (∃ S ⊆ Q, Q.card ≤ f*S.card ∧ g*μ P S ≤ (g-1)*μ P Q)

omit [Fintype X] [Fintype Y] in
/-- The initial area is at most two to s, and the initial measure is at
most two to v. Each phase costs at most twice the index length h. -/
theorem protocol (M : Matrix X Y ℤ) (μ : Finset X → Finset Y → ℕ) (f g c s h v : ℕ)
    (hf : 0<f) (hg : 0<g) (messages : f*(s+1)+1 ≤ 2^h)
    (mono : ∀ {L P : Finset X} {S Q : Finset Y}, L ⊆ P → S ⊆ Q → μ L S ≤ μ P Q)
    (zero : ∀ P Q, μ P Q=0 → Works M P Q c) (shrink : Shrinks M μ f g c)
    (P : Finset X) (Q : Finset Y) (size : P.card*Q.card ≤ 2^s) (initial : μ P Q ≤ 2^v) :
    Works M P Q ((2*h)*(g*(v+1))+c) := by
  let cut (m : ℕ) := ((g-1)*m)/g
  let cap (j : ℕ) := cut^[j] (2^v)
  have next (j : ℕ) : cap (j+1) = ((g-1)*cap j)/g := Function.iterate_succ_apply' ..
  have decay (j : ℕ) : g*cap (j+1) ≤ (g-1)*cap j := by
    rw [next,Nat.mul_comm]
    exact Nat.div_mul_le_self .. 
  have endCap : cap (g*(v+1))=0 := DensePeelSize.vanishes cap g v hg (Nat.le_refl _) decay
  have rec (t j : ℕ) (time : j+t=g*(v+1)) : ∀ P' : Finset X, ∀ Q' : Finset Y,
      P'.card*Q'.card ≤ 2^s → μ P' Q' ≤ cap j → Works M P' Q' ((2*h)*t+c) := by
    induction t generalizing j with
    | zero =>
      intro P' Q' _ above
      simp only [Nat.add_zero] at time
      rw [time,endCap] at above
      simpa only [Nat.mul_zero,Nat.zero_add] using zero P' Q' (Nat.eq_zero_of_le_zero above)
    | succ t ih =>
      intro P' Q' space above
      let b := (2*h)*t+c
      have attempt : Works M P' Q' (2*h+b) := by
        apply phase M b f s h hf P' Q' space messages
        intro U hu V hv
        have localcap := (mono hu hv).trans above
        have fits {L : Finset X} {S : Finset Y} (l : L ⊆ U) (r : S ⊆ V) :
            L.card*S.card ≤ 2^s := (Nat.mul_le_mul (Finset.card_le_card (l.trans hu)) (Finset.card_le_card (r.trans hv))).trans space
        have less {n : ℕ} (good : g*n ≤ (g-1)*μ U V) : n ≤ cap (j+1) := by
          rw [next]
          apply (Nat.le_div_iff_mul_le hg).mpr
          rw [Nat.mul_comm]
          exact good.trans (Nat.mul_le_mul_left _ localcap)
        rcases shrink U V with done|⟨L,sub,dens,down⟩|⟨S,sub,dens,down⟩
        · exact Or.inl (CentroidProtocol.restrict_works M done Finset.Subset.rfl Finset.Subset.rfl (by dsimp [b]; omega))
        · exact Or.inr (Or.inl ⟨L,sub,dens,ih (j+1) (by omega) L V (fits sub Finset.Subset.rfl) (less down)⟩)
        · exact Or.inr (Or.inr ⟨S,sub,dens,ih (j+1) (by omega) U S (fits Finset.Subset.rfl sub) (less down)⟩)
      simpa only [b,Nat.mul_succ,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using attempt
  exact rec (g*(v+1)) 0 (by omega) P Q size initial

end LogRank.DenseMeasureProtocol
