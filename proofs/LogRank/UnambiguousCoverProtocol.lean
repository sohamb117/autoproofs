import proofs.LogRank.TwoMessageProtocol

/-! The deterministic clique-versus-independent-set protocol of Yannakakis
applied to a disjoint cover of the one entries by rectangles. -/

namespace LogRank.UnambiguousCoverProtocol

open Finset Matrix UniversalCompletion TwoMessageProtocol

variable {X Y I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def pick (s : Finset I) : Option I :=
  if h : s.Nonempty then some h.choose else none

omit [Fintype I] [DecidableEq I] in
private theorem picked {s : Finset I} {v : I} (h : pick s=some v) : v∈s := by
  classical
  by_cases ex : s.Nonempty
  · have e : ex.choose=v := by simpa [pick,ex] using h
    exact e ▸ ex.choose_spec
  · simp [pick,ex] at h

omit [Fintype I] [DecidableEq I] in
private theorem absent {s : Finset I} (h : pick s=none) : ∀ v,v∉s := by
  classical
  intro v hv
  have ex : s.Nonempty := ⟨v,hv⟩
  simp [pick,ex] at h

/-- The label output tests whether a common index lies in the active set. -/
noncomputable def output (A : X → Finset I) (B : Y → Finset I) (S : Finset I) (x : X) (y : Y) : ℤ :=
  if ∃ i∈S,i∈A x ∧ i∈B y then 1 else 0

/-- Each successful announcement halves the active label set. A public
graph need only include the neighbor pairs occurring on Alice's side and
exclude those occurring on Bob's side. -/
theorem graph (A : X → Finset I) (B : Y → Finset I) (N : I → Finset I)
    (clique : ∀ x {u : I},u∈A x → ∀ v∈A x,u≠v → v∈N u)
    (stable : ∀ y {u : I},u∈B y → ∀ v∈B y,v∉N u)
    (h : ℕ) (labels : Fintype.card I+1≤2^h) :
    ∀ (d : ℕ) (S : Finset I), S.card<2^d →
      ∃ p : Protocol X Y,p.cost≤d*(2*h+1) ∧ ∀ x y,p.eval x y=output A B S x y := by
  classical
  have alphabet : Fintype.card (Option I)≤2^h := by simpa using labels
  intro d
  induction d with
  | zero =>
    intro S size
    have zero : S=∅ := Finset.card_eq_zero.mp (by simpa using size)
    exact ⟨.leaf 0,by simp [Protocol.cost],fun x y ↦ by simp [output,zero,Protocol.eval]⟩
  | succ d ih =>
    intro S size
    let small (v : I) := 2*(S∩N v).card≤S.card
    let R (x : X) := (S∩A x).filter small
    let C (y : Y) := (S∩B y).filter (fun v ↦ ¬small v)
    let tag (x : X) := pick (R x)
    let reply (_ : Option I) (y : Y) := pick (C y)
    let T := d*(2*h+1)
    suffices claim : ∃ p : Protocol X Y,p.cost≤h+h+(T+1) ∧ ∀ x y,p.eval x y=output A B S x y by
      obtain ⟨p,depth,ev⟩ := claim
      exact ⟨p,by dsimp only [T] at depth; rw [Nat.succ_mul]; omega,ev⟩
    apply compose (output A B S) tag reply h h (T+1) alphabet alphabet
    intro i j rows cols
    cases i with
    | some u =>
      let x₀ := Classical.choice rows
      have hu : u∈R x₀.val := picked x₀.property
      have shrinks := (Finset.mem_filter.mp hu).2
      change 2*(S∩N u).card≤S.card at shrinks
      have bound : (S∩N u).card<2^d := by rw [pow_succ] at size; omega
      obtain ⟨q,cost,ev⟩ := ih (S∩N u) bound
      let p := q.restrict (Subtype.val : RowCell tag (some u) → X) (Subtype.val : ColCell reply (some u) j → Y)
      refine ⟨.bob (fun y ↦ decide (u∈B y.val)) (.leaf 1) p,?_,?_⟩
      · simp [Protocol.cost,p,Protocol.cost_restrict,T,cost]
      · intro x y
        have member := (Finset.mem_inter.mp (Finset.mem_filter.mp (picked x.property : u∈R x.val)).1)
        change (if decide (u∈B y.val) then (1:ℤ) else p.eval x y)=output A B S x.val y.val
        by_cases present : u∈B y.val
        · simp [present,output,show ∃ v∈S,v∈A x.val ∧ v∈B y.val from ⟨u,member.1,member.2,present⟩]
        · have same : (∃ v∈S∩N u,v∈A x.val ∧ v∈B y.val) ↔ (∃ v∈S,v∈A x.val ∧ v∈B y.val) := by
            constructor
            · rintro ⟨v,hv,a,b⟩; exact ⟨v,(Finset.mem_inter.mp hv).1,a,b⟩
            · rintro ⟨v,hv,a,b⟩
              exact ⟨v,Finset.mem_inter.mpr ⟨hv,clique x.val member.2 v a (fun e ↦ present (e.symm ▸ b))⟩,a,b⟩
          simp only [p,Protocol.eval_restrict,ev,output,same]
          all_goals simp [present]
    | none =>
      cases j with
      | some u =>
        let y₀ := Classical.choice cols
        have hu : u∈C y₀.val := picked y₀.property
        have shrinks := (Finset.mem_filter.mp hu).2
        change ¬2*(S∩N u).card≤S.card at shrinks
        have partition : (S\(S∩N u)).card+(S∩N u).card=S.card :=
          Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
        have bound : (S\(S∩N u)).card<2^d := by rw [pow_succ] at size; omega
        obtain ⟨q,cost,ev⟩ := ih (S\(S∩N u)) bound
        let p := q.restrict (Subtype.val : RowCell tag none → X) (Subtype.val : ColCell reply none (some u) → Y)
        refine ⟨.alice (fun x ↦ decide (u∈A x.val)) (.leaf 1) p,?_,?_⟩
        · simp [Protocol.cost,p,Protocol.cost_restrict,T,cost]
        · intro x y
          have member := (Finset.mem_inter.mp (Finset.mem_filter.mp (picked y.property : u∈C y.val)).1)
          change (if decide (u∈A x.val) then (1:ℤ) else p.eval x y)=output A B S x.val y.val
          by_cases present : u∈A x.val
          · simp [present,output,show ∃ v∈S,v∈A x.val ∧ v∈B y.val from ⟨u,member.1,present,member.2⟩]
          · have same : (∃ v∈S\(S∩N u),v∈A x.val ∧ v∈B y.val) ↔ (∃ v∈S,v∈A x.val ∧ v∈B y.val) := by
              constructor
              · rintro ⟨v,hv,a,b⟩; exact ⟨v,(Finset.mem_sdiff.mp hv).1,a,b⟩
              · rintro ⟨v,hv,a,b⟩
                exact ⟨v,Finset.mem_sdiff.mpr ⟨hv,fun inc ↦ stable y.val member.2 v b (Finset.mem_inter.mp inc).2⟩,a,b⟩
            simp only [p,Protocol.eval_restrict,ev,output,same]
            all_goals simp [present]
      | none =>
        refine ⟨.leaf 0,Nat.zero_le _,?_⟩
        intro x y
        have no : ¬∃ v∈S,v∈A x.val ∧ v∈B y.val := by
          rintro ⟨v,hv,a,b⟩
          by_cases lo : small v
          · exact absent x.property v (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hv,a⟩,lo⟩)
          · exact absent y.property v (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hv,b⟩,lo⟩)
        change (0:ℤ)=output A B S x.val y.val
        simp [output,no]

/-- A (possibly empty) disjoint cover with fewer than 2^h rectangles
has a public-output deterministic protocol costing at most h(2h+1). -/
theorem protocol (A : X → Finset I) (B : Y → Finset I)
    (single : ∀ x y,(A x∩B y).card≤1) (h : ℕ) (labels : Fintype.card I+1≤2^h) :
    ∃ p : Protocol X Y,p.cost≤h*(2*h+1) ∧ ∀ x y,p.eval x y=((A x∩B y).card : ℤ) := by
  classical
  let N (u : I) := Finset.univ.filter (fun v ↦ u≠v ∧ ∃ x,u∈A x ∧ v∈A x)
  have clique (x : X) {u : I} (hu : u∈A x) (v : I) (hv : v∈A x) (diff : u≠v) : v∈N u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff,x,hu,hv⟩
  have stable (y : Y) {u : I} (hu : u∈B y) (v : I) (hv : v∈B y) : v∉N u := by
    rintro h
    obtain ⟨diff,x,au,av⟩ := (Finset.mem_filter.mp h).2
    exact diff (Finset.card_le_one.mp (single x y) u (Finset.mem_inter.mpr ⟨au,hu⟩) v (Finset.mem_inter.mpr ⟨av,hv⟩))
  obtain ⟨p,cost,ev⟩ := graph A B N (fun x {_} hu v hv d ↦ clique x hu v hv d) (fun y {_} hu v hv ↦ stable y hu v hv) h labels h Finset.univ (by simpa using labels)
  refine ⟨p,cost,fun x y ↦ (ev x y).trans ?_⟩
  by_cases e : (A x∩B y).Nonempty
  · obtain ⟨u,hu⟩ := e
    have some : ∃ v∈(Finset.univ : Finset I),v∈A x ∧ v∈B y := ⟨u,Finset.mem_univ _,Finset.mem_inter.mp hu⟩
    have one := single x y
    have pos := Finset.card_pos.mpr ⟨u,hu⟩
    simp only [output,if_pos some]; omega
  · have no : ¬∃ v∈(Finset.univ : Finset I),v∈A x ∧ v∈B y := by
      rintro ⟨v,_,a,b⟩; exact e ⟨v,Finset.mem_inter.mpr ⟨a,b⟩⟩
    rw [output,if_neg no,Finset.not_nonempty_iff_eq_empty.mp e]
    simp

end LogRank.UnambiguousCoverProtocol
