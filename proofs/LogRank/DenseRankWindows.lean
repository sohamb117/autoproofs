import proofs.LogRank.DenseMeasureProtocol

/-! A dense slab may select an index from an unrestricted collection of rank
functions. Within a window of the ambient rank, only a bounded number of
distinct indices can be substantially deficient on one rectangle. -/

namespace LogRank.DenseRankWindows

open RankCutProtocol DensePeelSchedule

variable {X Y I : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq I]

def balance (R B : ℕ) (E : Finset I) (m : I → ℕ) : ℕ :=
  (max 1 R)^(B-E.card) * ∏ i ∈ E,m i

theorem add_index (R B g : ℕ) (E : Finset I) (m t : I → ℕ) (i : I)
    (mon : ∀ j, t j ≤ m j) (src : m i ≤ R) (hit : g*t i ≤ (g-1)*m i)
    (room : (insert i E).card ≤ B) :
    g*balance R B (insert i E) t ≤ (g-1)*balance R B E m := by
  let S := max 1 R
  have prod_le (U : Finset I) : (∏ j ∈ U,t j) ≤ ∏ j ∈ U,m j :=
    Finset.prod_le_prod' (fun j _ ↦ mon j)
  by_cases hi : i ∈ E
  · rw [Finset.insert_eq_of_mem hi]
    have split (l : I → ℕ) : (∏ j ∈ E,l j) = l i*(∏ j ∈ E.erase i,l j) := (Finset.mul_prod_erase _ l hi).symm
    dsimp only [balance]
    rw [split t,split m]
    calc _ = ((g*t i)*(∏ j ∈ E.erase i,t j))*S^(B-E.card) := by dsimp [S]; ring
         _ ≤ (((g-1)*m i)*(∏ j ∈ E.erase i,m j))*S^(B-E.card) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul hit (prod_le _))
         _ = _ := by dsimp [S]; ring
  · rw [Finset.card_insert_of_not_mem hi] at room
    have exp : B-E.card = (B-(E.card+1))+1 := by omega
    let n := B-(E.card+1)
    have h := hit.trans (Nat.mul_le_mul_left (g-1) (src.trans (Nat.le_max_right 1 R)))
    have target := Nat.mul_le_mul_right (S^n) (Nat.mul_le_mul h (prod_le E))
    dsimp only [balance]
    rw [Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,exp,pow_succ]
    exact (by simpa only [S,n,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using target)

def cap (g v j : ℕ) := (fun z : ℕ ↦ ((g-1)*z)/g)^[j] (2^v)

theorem cap_next (g v j : ℕ) : cap g v (j+1) = ((g-1)*cap g v j)/g :=
  Function.iterate_succ_apply' ..

theorem cap_zero (g v : ℕ) (hg : 0<g) : cap g v (g*(v+1))=0 := by
  apply DensePeelSize.vanishes (cap g v) g v hg (Nat.le_refl _)
  intro j
  rw [cap_next,Nat.mul_comm]
  exact Nat.div_mul_le_self ..

private theorem cap_le (g v j : ℕ) (hg : 0<g) : cap g v j ≤ 2^v := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [cap_next]
    apply le_trans _ ih
    apply (Nat.div_le_iff_le_mul_add_pred hg).mpr
    have h := Nat.mul_le_mul_right (cap g v j) (Nat.sub_le g 1)
    omega

theorem less_cap (g v j a p : ℕ) (hg : 0<g) (mon : p ≤ cap g v j)
    (hit : g*a ≤ (g-1)*p) : a ≤ cap g v (j+1) := by
  rw [cap_next]
  apply (Nat.le_div_iff_mul_le hg).mpr
  rw [Nat.mul_comm]
  exact hit.trans (Nat.mul_le_mul_left _ mon)

variable (H : Finset X → Finset Y → ℕ) (m : I → Finset X → Finset Y → ℕ)

def Slabs (M : Matrix X Y ℤ) (f g c : ℕ) : Prop :=
  ∀ P Q, Works M P Q c ∨
  (∃ L ⊆ P, P.card ≤ f*L.card ∧ ∃ i, g*m i L Q ≤ (g-1)*m i P Q) ∨
  (∃ S ⊆ Q, Q.card ≤ f*S.card ∧ ∃ i, g*m i P S ≤ (g-1)*m i P Q)

def Packed (g d B : ℕ) : Prop :=
  ∀ R ≤ 2^d, ∀ P Q, H P Q ≤ R → (2*g-1)*R < (2*g)*H P Q →
    ∀ E : Finset I, (∀ i ∈ E, g*m i P Q ≤ (g-1)*R) → E.card ≤ B

private theorem window (M : Matrix X Y ℤ) (f g c s h d B R b : ℕ)
    (hf : 0<f) (hg : 0<g) (limit : R ≤ 2^d) (cheap : c≤b)
    (messages : f*(s+1)+1 ≤ 2^h)
    (hm : ∀ {L P : Finset X} {S Q : Finset Y}, L⊆P → S⊆Q → H L S ≤ H P Q)
    (mm : ∀ i {L P : Finset X} {S Q : Finset Y}, L⊆P → S⊆Q → m i L S ≤ m i P Q)
    (under : ∀ i P Q, m i P Q ≤ H P Q)
    (zero : ∀ i P Q, m i P Q=0 → Works M P Q c)
    (slabs : Slabs m M f g c) (packing : Packed H m g d B)
    (next_window : ∀ P Q, P.card*Q.card ≤ 2^s → (2*g)*H P Q ≤ (2*g-1)*R → Works M P Q b)
    (P : Finset X) (Q : Finset Y) (size : P.card*Q.card ≤ 2^s) (rank : H P Q ≤ R) :
    Works M P Q ((2*h)*(g*(B*d+1))+b) := by
  classical
  let weight (E : Finset I) (P : Finset X) (Q : Finset Y) := balance R B E (fun i ↦ m i P Q)
  have rec (t j : ℕ) (time : j+t=g*(B*d+1)) : ∀ E P Q,
      P.card*Q.card ≤ 2^s → H P Q ≤ R → (∀ i ∈ E, g*m i P Q ≤ (g-1)*R) →
      weight E P Q ≤ cap g (B*d) j → Works M P Q ((2*h)*t+b) := by
    induction t generalizing j with
    | zero =>
      intro E P Q _ _ _ budget
      simp only [Nat.add_zero] at time
      rw [time,cap_zero g (B*d) hg] at budget
      have ex : ∃ i∈E,m i P Q=0 := by
        by_contra! no
        have prodpos : 0 < ∏ i∈E,m i P Q := Finset.prod_pos (fun i hi ↦ Nat.pos_of_ne_zero (no i hi))
        have powpos : 0<(max 1 R)^(B-E.card) := pow_pos (lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left ..)) _
        exact (Nat.not_lt_of_ge budget) (Nat.mul_pos powpos prodpos)
      obtain ⟨i,_,z⟩ := ex
      exact CentroidProtocol.restrict_works M (zero i P Q z) Finset.Subset.rfl Finset.Subset.rfl (by omega)
    | succ t ih =>
      intro E P Q span root deficient budget
      let localCost := (2*h)*t+b
      have attempt : Works M P Q (2*h+localCost) := by
        apply phase M localCost f s h hf P Q span messages
        intro U hu V hv
        have fits {L : Finset X} {S : Finset Y} (l : L ⊆ U) (r : S ⊆ V) :
            L.card*S.card ≤ 2^s := (Nat.mul_le_mul (Finset.card_le_card (l.trans hu)) (Finset.card_le_card (r.trans hv))).trans span
        have work {L : Finset X} {S : Finset Y} (l : L⊆U) (r : S⊆V) (i : I)
            (hit : g*m i L S ≤ (g-1)*m i U V) : Works M L S localCost := by
          by_cases dropped : (2*g)*H L S ≤ (2*g-1)*R
          · exact CentroidProtocol.restrict_works M (next_window L S (fits l r) dropped) Finset.Subset.rfl Finset.Subset.rfl (by dsimp [localCost]; omega)
          have bound := (hm (l.trans hu) (r.trans hv)).trans root
          have source := (under i U V).trans ((hm hu hv).trans root)
          have keep (j : I) (hj : j ∈ insert i E) : g*m j L S ≤ (g-1)*R := by
            rcases Finset.mem_insert.mp hj with rfl|old
            · exact hit.trans (Nat.mul_le_mul_left _ source)
            · exact (Nat.mul_le_mul_left _ (mm j (l.trans hu) (r.trans hv))).trans (deficient j old)
          have room := packing R limit L S bound (Nat.lt_of_not_ge dropped) (insert i E) keep
          have drop := add_index R B g E (fun k ↦ m k P Q) (fun k ↦ m k L S) i
            (fun k ↦ mm k (l.trans hu) (r.trans hv)) ((under i P Q).trans root)
            (hit.trans (Nat.mul_le_mul_left _ (mm i hu hv))) room
          exact ih (j+1) (by omega) (insert i E) L S (fits l r) bound keep (less_cap g (B*d) j _ _ hg budget drop)
        rcases slabs U V with done|⟨L,sub,dens,i,down⟩|⟨S,sub,dens,i,down⟩
        · exact Or.inl (CentroidProtocol.restrict_works M done Finset.Subset.rfl Finset.Subset.rfl (by dsimp [localCost]; omega))
        · exact Or.inr (Or.inl ⟨L,sub,dens,work sub Finset.Subset.rfl i down⟩)
        · exact Or.inr (Or.inr ⟨S,sub,dens,work Finset.Subset.rfl sub i down⟩)
      simpa only [localCost,Nat.mul_succ,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using attempt
  apply rec (g*(B*d+1)) 0 (by omega) ∅ P Q size rank (by simp)
  change balance R B ∅ (fun i ↦ m i P Q) ≤ 2^(B*d)
  have small : max 1 R ≤ 2^d := max_le (Nat.one_le_two_pow) limit
  simpa [balance,pow_mul,Nat.mul_comm B d] using Nat.pow_le_pow_left small B

/-- Density and the maximum simultaneous number B of deficient indices
control the depth. There is no cardinality assumption on the family I. -/
theorem protocol (M : Matrix X Y ℤ) (f g c s h d B : ℕ) (hf : 0<f) (hg : 0<g)
    (messages : f*(s+1)+1 ≤ 2^h)
    (hm : ∀ {L P : Finset X} {S Q : Finset Y}, L⊆P → S⊆Q → H L S ≤ H P Q)
    (mm : ∀ i {L P : Finset X} {S Q : Finset Y}, L⊆P → S⊆Q → m i L S ≤ m i P Q)
    (under : ∀ i P Q, m i P Q ≤ H P Q)
    (zero : ∀ i P Q, m i P Q=0 → Works M P Q c) (hzero : ∀ P Q, H P Q=0 → Works M P Q c)
    (slabs : Slabs m M f g c) (packing : Packed H m g d B)
    (P : Finset X) (Q : Finset Y) (size : P.card*Q.card ≤ 2^s) (rank : H P Q ≤ 2^d) :
    Works M P Q (((2*h)*(g*(B*d+1)))*((2*g)*(d+1))+c) := by
  let stage := (2*h)*(g*(B*d+1))
  have rec (t j : ℕ) (time : j+t=(2*g)*(d+1)) : ∀ P Q,
      P.card*Q.card ≤ 2^s → H P Q ≤ cap (2*g) d j → Works M P Q (stage*t+c) := by
    induction t generalizing j with
    | zero =>
      intro P Q _ below
      simp only [Nat.add_zero] at time
      rw [time,cap_zero (2*g) d (by omega)] at below
      simpa only [Nat.mul_zero,Nat.zero_add] using hzero P Q (Nat.eq_zero_of_le_zero below)
    | succ t ih =>
      intro P Q space below
      have work := window H m M f g c s h d B (cap (2*g) d j) (stage*t+c) hf hg
        (cap_le _ _ _ (by omega)) (by omega) messages (fun a b ↦ hm a b) mm
        under zero slabs packing (fun L S fits hit ↦ ih (j+1) (by omega) L S fits (less_cap (2*g) d j _ _ (by omega) (Nat.le_refl _) hit))
        P Q space below
      simpa only [stage,Nat.mul_succ,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using work
  exact rec ((2*g)*(d+1)) 0 (by omega) P Q size rank

end LogRank.DenseRankWindows
