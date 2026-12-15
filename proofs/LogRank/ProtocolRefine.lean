import proofs.LogRank.ProtocolRectangle

/-! A protocol can continue from its transcript rectangle. Each leaf
may use a different continuation with the same worst-case bit budget. -/

namespace LogRank.ProtocolRefine

open Finset UniversalCompletion

variable {X Y : Type*}

def On (p : Protocol X Y) (goal : X→Y→ℤ) (P : Finset X) (Q : Finset Y) : Prop :=
  ∀ x∈P,∀ y∈Q,p.eval x y=goal x y

def Solves (goal : X→Y→ℤ) (P : Finset X) (Q : Finset Y) (b : ℕ) : Prop :=
  ∃ p : Protocol X Y,p.cost≤b ∧ On p goal P Q

theorem refine (p : Protocol X Y) (goal : X→Y→ℤ) (P : Finset X) (Q : Finset Y) (b : ℕ)
    (leaf : ∀ L⊆P,∀ S⊆Q,∀ z : ℤ, On p (fun _ _ ↦ z) L S → Solves goal L S b) :
    Solves goal P Q (p.cost+b) := by
  classical
  induction p generalizing P Q with
  | leaf z => simpa only [Protocol.cost,zero_add] using leaf P Finset.Subset.rfl Q Finset.Subset.rfl z (fun _ _ _ _ ↦ rfl)
  | alice t yes no iy ineg =>
    let L := P.filter (fun x ↦ t x=true)
    let N := P.filter (fun x ↦ t x=false)
    obtain ⟨g,cg,eg⟩ := iy L Q (fun U u V v z fixed ↦
      leaf U (u.trans (Finset.filter_subset ..)) V v z (fun x hx y hy ↦ by
        rw [Protocol.eval,(Finset.mem_filter.mp (u hx)).2]; exact fixed x hx y hy))
    obtain ⟨n,cn,en⟩ := ineg N Q (fun U u V v z fixed ↦
      leaf U (u.trans (Finset.filter_subset ..)) V v z (fun x hx y hy ↦ by
        rw [Protocol.eval,(Finset.mem_filter.mp (u hx)).2]; exact fixed x hx y hy))
    refine ⟨.alice t g n,?_,?_⟩
    · change max g.cost n.cost+1≤max yes.cost no.cost+1+b
      omega
    · intro x hx y hy
      cases h : t x <;> simp only [Protocol.eval,h,Bool.false_eq_true,ite_false,ite_true]
      · exact en x (Finset.mem_filter.mpr ⟨hx,h⟩) y hy
      · exact eg x (Finset.mem_filter.mpr ⟨hx,h⟩) y hy
  | bob t yes no iy ineg =>
    let L := Q.filter (fun y ↦ t y=true)
    let N := Q.filter (fun y ↦ t y=false)
    obtain ⟨g,cg,eg⟩ := iy P L (fun U u V v z fixed ↦
      leaf U u V (v.trans (Finset.filter_subset ..)) z (fun x hx y hy ↦ by
        rw [Protocol.eval,(Finset.mem_filter.mp (v hy)).2]; exact fixed x hx y hy))
    obtain ⟨n,cn,en⟩ := ineg P N (fun U u V v z fixed ↦
      leaf U u V (v.trans (Finset.filter_subset ..)) z (fun x hx y hy ↦ by
        rw [Protocol.eval,(Finset.mem_filter.mp (v hy)).2]; exact fixed x hx y hy))
    refine ⟨.bob t g n,?_,?_⟩
    · change max g.cost n.cost+1≤max yes.cost no.cost+1+b
      omega
    · intro x hx y hy
      cases h : t y <;> simp only [Protocol.eval,h,Bool.false_eq_true,ite_false,ite_true]
      · exact en x hx y (Finset.mem_filter.mpr ⟨hy,h⟩)
      · exact eg x hx y (Finset.mem_filter.mpr ⟨hy,h⟩)

end LogRank.ProtocolRefine
