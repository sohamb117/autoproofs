import proofs.LogRank.TwoMessageProtocol

/-! The Yannakakis clique-versus-independent-set protocol with a publicly
named witness. When the unique hit is announced, the successful leaf
returns its prescribed integer name. An empty intersection returns zero.
This uses exactly the same worst-case bound as the decision protocol. -/

namespace LogRank.NamedWitnessProtocol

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

private def output (A : X → Finset I) (B : Y → Finset I) (name : I → ℤ)
    (S : Finset I) (x : X) (y : Y) := ∑ i ∈ S∩(A x∩B y),name i

omit [Fintype I] in
private theorem found (name : I → ℤ) {S U V : Finset I} (single : (U∩V).card≤1)
    {i : I} (hs : i∈S) (hu : i∈U) (hv : i∈V) : (∑ j ∈ S∩(U∩V),name j)=name i := by
  have hit : i∈U∩V := mem_inter.mpr ⟨hu,hv⟩
  apply sum_eq_single i
  · intro j hj diff
    exact (diff (card_le_one.mp single j (mem_inter.mp hj).2 i hit)).elim
  · exact fun miss ↦ (miss (mem_inter.mpr ⟨hs,hit⟩)).elim

omit [Fintype I] in
private theorem preserve (name : I → ℤ) {T S U V : Finset I} (inside : T⊆S)
    (keep : ∀ i∈S,i∈U → i∈V → i∈T) :
    (∑ i∈T∩(U∩V),name i)=∑ i∈S∩(U∩V),name i := by
  have same : T∩(U∩V)=S∩(U∩V) := by
    ext i
    simp only [mem_inter]
    exact ⟨fun ⟨ht,hu,hv⟩ ↦ ⟨inside ht,hu,hv⟩,fun ⟨hs,hu,hv⟩ ↦ ⟨keep i hs hu hv,hu,hv⟩⟩
  rw [same]

private theorem graph (A : X → Finset I) (B : Y → Finset I) (N : I → Finset I) (name : I → ℤ)
    (single : ∀ x y,(A x∩B y).card≤1)
    (clique : ∀ x {u : I},u∈A x → ∀ v∈A x,u≠v → v∈N u)
    (stable : ∀ y {u : I},u∈B y → ∀ v∈B y,v∉N u)
    (h : ℕ) (labels : Fintype.card I+1≤2^h) :
    ∀ (d : ℕ) (S : Finset I), S.card<2^d →
      ∃ p : Protocol X Y,p.cost≤d*(2*h+1) ∧ ∀ x y,p.eval x y=output A B name S x y := by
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
    suffices claim : ∃ p : Protocol X Y,p.cost≤h+h+(T+1) ∧ ∀ x y,p.eval x y=output A B name S x y by
      obtain ⟨p,depth,ev⟩ := claim
      exact ⟨p,by dsimp only [T] at depth; rw [Nat.succ_mul]; omega,ev⟩
    apply compose (output A B name S) tag reply h h (T+1) alphabet alphabet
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
      refine ⟨.bob (fun y ↦ decide (u∈B y.val)) (.leaf (name u)) p,?_,?_⟩
      · simp [Protocol.cost,p,Protocol.cost_restrict,T,cost]
      · intro x y
        have member := (Finset.mem_inter.mp (Finset.mem_filter.mp (picked x.property : u∈R x.val)).1)
        change (if decide (u∈B y.val) then name u else p.eval x y)=output A B name S x.val y.val
        by_cases present : u∈B y.val
        · simpa [present,output] using (found name (single x.val y.val) member.1 member.2 present).symm
        · have keep (v : I) (hs : v∈S) (ha : v∈A x.val) (hb : v∈B y.val) : v∈S∩N u :=
            mem_inter.mpr ⟨hs,clique x.val member.2 v ha (fun e ↦ present (e.symm ▸ hb))⟩
          simpa [present,p,Protocol.eval_restrict,ev,output] using preserve name inter_subset_left keep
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
        refine ⟨.alice (fun x ↦ decide (u∈A x.val)) (.leaf (name u)) p,?_,?_⟩
        · simp [Protocol.cost,p,Protocol.cost_restrict,T,cost]
        · intro x y
          have member := (Finset.mem_inter.mp (Finset.mem_filter.mp (picked y.property : u∈C y.val)).1)
          change (if decide (u∈A x.val) then name u else p.eval x y)=output A B name S x.val y.val
          by_cases present : u∈A x.val
          · simpa [present,output] using (found name (single x.val y.val) member.1 present member.2).symm
          · have keep (v : I) (hs : v∈S) (ha : v∈A x.val) (hb : v∈B y.val) : v∈S\(S∩N u) :=
              mem_sdiff.mpr ⟨hs,fun inc ↦ stable y.val member.2 v hb (mem_inter.mp inc).2⟩
            simpa [present,p,Protocol.eval_restrict,ev,output] using preserve name sdiff_subset keep
      | none =>
        refine ⟨.leaf 0,Nat.zero_le _,?_⟩
        intro x y
        have no : ¬∃ v∈S,v∈A x.val ∧ v∈B y.val := by
          rintro ⟨v,hv,a,b⟩
          by_cases lo : small v
          · exact absent x.property v (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hv,a⟩,lo⟩)
          · exact absent y.property v (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hv,b⟩,lo⟩)
        have empty : S∩(A x.val∩B y.val)=∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨v,hv⟩
          obtain ⟨hs,hv'⟩ := mem_inter.mp hv
          exact no ⟨v,hs,mem_inter.mp hv'⟩
        change (0:ℤ)=output A B name S x.val y.val
        simp [output,empty]

/-- A deterministic public-output protocol for any integer naming of the
unique common label. Row and column input types can be infinite. -/
theorem protocol (A : X → Finset I) (B : Y → Finset I) (name : I → ℤ)
    (single : ∀ x y,(A x∩B y).card≤1) (h : ℕ) (labels : Fintype.card I+1≤2^h) :
    ∃ p : Protocol X Y,p.cost≤h*(2*h+1) ∧ ∀ x y,p.eval x y=∑ i∈A x∩B y,name i := by
  classical
  let N (u : I) := Finset.univ.filter (fun v ↦ u≠v ∧ ∃ x,u∈A x ∧ v∈A x)
  have clique (x : X) {u : I} (hu : u∈A x) (v : I) (hv : v∈A x) (diff : u≠v) : v∈N u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff,x,hu,hv⟩
  have stable (y : Y) {u : I} (hu : u∈B y) (v : I) (hv : v∈B y) : v∉N u := by
    rintro h
    obtain ⟨diff,x,au,av⟩ := (Finset.mem_filter.mp h).2
    exact diff (Finset.card_le_one.mp (single x y) u (Finset.mem_inter.mpr ⟨au,hu⟩) v (Finset.mem_inter.mpr ⟨av,hv⟩))
  obtain ⟨p,cost,ev⟩ := graph A B N name single
    (fun x {_} hu v hv d ↦ clique x hu v hv d) (fun y {_} hu v hv ↦ stable y hu v hv)
    h labels h univ (by simpa using labels)
  exact ⟨p,cost,fun x y ↦ by simpa [output] using ev x y⟩

end LogRank.NamedWitnessProtocol
