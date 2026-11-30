import proofs.LogRank.DensePeelProtocol
import proofs.LogRank.DensePeelSize

/-! A dense removable row or column set at every residual position gives
a short public schedule. The first matching position can be communicated
by the compressed peeling protocol. -/

namespace LogRank.DensePeelSchedule

open RankCutProtocol DensePeelProtocol

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Progress (M : Matrix X Y ℤ) (b f : ℕ) (P : Finset X) (Q : Finset Y) : Prop :=
  Works M P Q b ∨
  (∃ L ⊆ P, P.card ≤ f*L.card ∧ Works M L Q b) ∨
  (∃ S ⊆ Q, Q.card ≤ f*S.card ∧ Works M P S b)

private def Next (M : Matrix X Y ℤ) (b : ℕ) (s t : Finset X × Finset Y) : Prop :=
  Works M s.1 s.2 b ∨
  (∃ L ⊆ s.1, Works M L s.2 b ∧ t=(s.1 \ L,s.2)) ∨
  (∃ S ⊆ s.2, Works M s.1 S b ∧ t=(s.1,s.2 \ S))

private def area (s : Finset X × Finset Y) := s.1.card*s.2.card

private theorem shrink {D : Type*} [DecidableEq D] (f : ℕ) (pos : 0<f) {P L : Finset D}
    (sub : L ⊆ P) (density : P.card ≤ f*L.card) :
    f*(P \ L).card ≤ (f-1)*P.card := by
  have sum := Finset.card_sdiff_add_card_eq_card sub
  have eqn := congrArg (fun n ↦ f*n) sum
  simp only [Nat.mul_add] at eqn
  have expand := Nat.add_mul (f-1) 1 P.card
  rw [Nat.sub_add_cancel pos,one_mul] at expand
  omega

omit [Fintype X] [Fintype Y] in
private theorem next_exists (M : Matrix X Y ℤ) (b f : ℕ) (hf : 0<f) (s : Finset X × Finset Y)
    (h : Progress M b f s.1 s.2) : ∃ t : Finset X × Finset Y,
    t.1 ⊆ s.1 ∧ t.2 ⊆ s.2 ∧ f*area t ≤ (f-1)*area s ∧ Next M b s t := by
  rcases h with done|⟨L,sub,den,work⟩|⟨S,sub,den,work⟩
  · exact ⟨(∅,∅),Finset.empty_subset _,Finset.empty_subset _,by simp [area],Or.inl done⟩
  · refine ⟨(s.1 \ L,s.2),Finset.sdiff_subset,Finset.Subset.rfl,?_,Or.inr (Or.inl ⟨L,sub,work,rfl⟩)⟩
    simpa only [area,←Nat.mul_assoc] using Nat.mul_le_mul_right s.2.card (shrink f hf sub den)
  · refine ⟨(s.1,s.2 \ S),Finset.Subset.rfl,Finset.sdiff_subset,?_,Or.inr (Or.inr ⟨S,sub,work,rfl⟩)⟩
    simpa only [area,Nat.mul_left_comm] using Nat.mul_le_mul_left s.1.card (shrink f hf sub den)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem empty_works (M : Matrix X Y ℤ) (b : ℕ) (s : Finset X × Finset Y) (zero : area s=0) :
    Works M s.1 s.2 b := by
  refine ⟨.leaf 0,Nat.zero_le _,fun x y ↦ ?_⟩
  have hx := Finset.card_pos.mpr (show s.1.Nonempty from ⟨x.val,x.property⟩)
  have hy := Finset.card_pos.mpr (show s.2.Nonempty from ⟨y.val,y.property⟩)
  exact ((Nat.mul_pos hx hy).ne' zero).elim

omit [Fintype X] [Fintype Y] in
private theorem peel_path (M : Matrix X Y ℤ) (b : ℕ) (walk : ℕ → Finset X × Finset Y)
    (step : ∀ j, Next M b (walk j) (walk (j+1))) (m j : ℕ)
    (end_work : Works M (walk (j+m)).1 (walk (j+m)).2 b) :
    ∃ t ≤ m, Peel M b (walk j).1 (walk j).2 t := by
  induction m generalizing j with
  | zero => exact ⟨0,by omega,.stop (by simpa using end_work)⟩
  | succ m ih =>
    rcases step j with done|⟨L,sub,work,eqn⟩|⟨S,sub,work,eqn⟩
    · exact ⟨0,by omega,.stop done⟩
    · obtain ⟨t,ht,tail⟩ := ih (j+1) (by simpa only [show j+1+m=j+(m+1) by omega] using end_work)
      rw [eqn] at tail
      exact ⟨t+1,by omega,.row sub work tail⟩
    · obtain ⟨t,ht,tail⟩ := ih (j+1) (by simpa only [show j+1+m=j+(m+1) by omega] using end_work)
      rw [eqn] at tail
      exact ⟨t+1,by omega,.col sub work tail⟩

omit [Fintype X] [Fintype Y] in
theorem phase (M : Matrix X Y ℤ) (b f s h : ℕ) (hf : 0<f) (P : Finset X) (Q : Finset Y)
    (size : P.card*Q.card ≤ 2^s) (messages : f*(s+1)+1 ≤ 2^h)
    (progress : ∀ L ⊆ P, ∀ S ⊆ Q, Progress M b f L S) :
    Works M P Q (2*h+b) := by
  classical
  let State := {z : Finset X × Finset Y // z.1 ⊆ P ∧ z.2 ⊆ Q}
  have choices (z : State) : ∃ t : State, f*area t.val ≤ (f-1)*area z.val ∧ Next M b z.val t.val := by
    obtain ⟨t,l,r,shrink,ok⟩ := next_exists M b f hf z.val (progress _ z.property.1 _ z.property.2)
    exact ⟨⟨t,l.trans z.property.1,r.trans z.property.2⟩,shrink,ok⟩
  let move (z : State) : State := (choices z).choose
  let start : State := ⟨(P,Q),Finset.Subset.rfl,Finset.Subset.rfl⟩
  let walk (j : ℕ) := (move^[j] start).val
  have next (j : ℕ) : move^[j+1] start = move (move^[j] start) := Function.iterate_succ_apply' ..
  have decay (j : ℕ) : f*area (walk (j+1)) ≤ (f-1)*area (walk j) := by
    simpa only [walk,next] using (choices (move^[j] start)).choose_spec.1
  have advance (j : ℕ) : Next M b (walk j) (walk (j+1)) := by
    simpa only [walk,next] using (choices (move^[j] start)).choose_spec.2
  have vanish := DensePeelSize.vanishes (fun j ↦ area (walk j)) f s hf size decay
  have endWork := empty_works M b _ vanish
  obtain ⟨t,le,path⟩ := peel_path M b walk advance (f*(s+1)) 0 (by simpa using endWork)
  apply DensePeelProtocol.compressed path
  omega

end LogRank.DensePeelSchedule
