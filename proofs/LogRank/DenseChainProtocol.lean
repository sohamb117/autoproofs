import proofs.LogRank.DensePeelSchedule
import proofs.LogRank.CentroidProtocol

/-! A bound on the number of successive rank-reducing hits bounds the
number of public peeling phases. Missed trials cost only two schedule
indices per phase. -/

namespace LogRank.DenseChainProtocol

open RankCutProtocol DensePeelSchedule
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
abbrev State (X Y : Type*) := Finset X × Finset Y

def Progress (M : Matrix X Y ℤ) (step : State X Y → State X Y → Prop) (f c : ℕ) : Prop :=
  ∀ P Q, ∀ U ⊆ P, ∀ V ⊆ Q, Works M U V c ∨
    (∃ L ⊆ U,U.card ≤ f*L.card ∧ step (P,Q) (L,V)) ∨
    (∃ S ⊆ V,V.card ≤ f*S.card ∧ step (P,Q) (U,S))

private theorem append {Z : Type*} (step : Z→Z→Prop) (a : ℕ → Z) (n : ℕ)
    (path : ∀ j<n,step (a j) (a (j+1))) (z : Z) (hit : step (a n) z) :
    ∃ b : ℕ → Z, b (n+1)=z ∧ ∀ j<n+1,step (b j) (b (j+1)) := by
  let b (j : ℕ) := if j ≤ n then a j else z
  refine ⟨b,by simp [b],?_⟩
  intro j hj
  by_cases h : j=n
  · subst j; simpa [b] using hit
  · have lt : j<n := by omega
    simpa [b,lt.le,show j+1≤n by omega] using path j lt

theorem protocol (M : Matrix X Y ℤ) (step : State X Y → State X Y → Prop)
    (c f s h N : ℕ) (hf : 0<f) (messages : f*(s+1)+1 ≤ 2^h)
    (bounded : ∀ a : ℕ→State X Y, ∀ n,(∀ j<n,step (a j) (a (j+1))) → n≤N)
    (progress : Progress M step f c) (P : Finset X) (Q : Finset Y) (size : P.card*Q.card ≤ 2^s) :
    Works M P Q ((2*h)*N+c) := by
  have rec (t n : ℕ) (time : t+n=N) (a : ℕ→State X Y)
      (path : ∀ j<n,step (a j) (a (j+1))) (size : (a n).1.card*(a n).2.card ≤ 2^s) :
      Works M (a n).1 (a n).2 ((2*h)*t+c) := by
    induction t generalizing n a with
    | zero =>
      have no (z : State X Y) (hit : step (a n) z) : False := by
        obtain ⟨b,_,full⟩ := append step a n path z hit
        have cap := bounded b (n+1) full
        omega
      rcases progress (a n).1 (a n).2 _ Finset.Subset.rfl _ Finset.Subset.rfl with
        done|⟨L,_,_,hit⟩|⟨S,_,_,hit⟩
      · simpa using done
      · exact (no _ hit).elim
      · exact (no _ hit).elim
    | succ t ih =>
      let b := (2*h)*t+c
      have attempt : Works M (a n).1 (a n).2 (2*h+b) := by
        apply phase M b f s h hf _ _ size messages
        intro U hu V hv
        have lower {L : Finset X} {S : Finset Y} (l : L ⊆ U) (r : S ⊆ V)
            (hit : step (a n) (L,S)) : Works M L S b := by
          obtain ⟨walk,dest,full⟩ := append step a n path (L,S) hit
          have dims : (walk (n+1)).1.card*(walk (n+1)).2.card ≤ 2^s := by
            rw [dest]
            exact (Nat.mul_le_mul (Finset.card_le_card (l.trans hu)) (Finset.card_le_card (r.trans hv))).trans size
          have work := ih (n+1) (by omega) walk full dims
          simpa only [dest] using work
        rcases progress (a n).1 (a n).2 U hu V hv with done|⟨L,l,den,hit⟩|⟨S,r,den,hit⟩
        · exact Or.inl (CentroidProtocol.restrict_works M done Finset.Subset.rfl Finset.Subset.rfl (by dsimp [b]; omega))
        · exact Or.inr (Or.inl ⟨L,l,den,lower l Finset.Subset.rfl hit⟩)
        · exact Or.inr (Or.inr ⟨S,r,den,lower Finset.Subset.rfl r hit⟩)
      simpa only [b,Nat.mul_succ,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using attempt
  exact rec N 0 (by omega) (fun _ ↦ (P,Q)) (by simp) size

end LogRank.DenseChainProtocol
