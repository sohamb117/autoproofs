import conjectures.SpanningTreeLeaves.Proof
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

namespace Autoproofs.Transmission

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
def Total (D : Finset V) := ∀ v, ∃ w ∈ D, G.Adj v w
def transmission (c : V) := ∑ v, G.dist v c

theorem root_bound (hc : G.Connected) (hn : 1 < Fintype.card V) (c : V) :
    ∃ D : Finset V, Total G D ∧ D.card ≤ 1 + (transmission G c + 2) / 3 := by
  classical
  obtain ⟨p,hp⟩ := Leaves.parentMap hc c
  let d := fun x => G.dist x c
  let I := univ.filter fun x => x ≠ c ∧ ∃ y, y ≠ c ∧ p y = x
  have memI (x : V) : x ∈ I ↔ x ≠ c ∧ ∃ y, y ≠ c ∧ p y = x := by simp [I]
  by_cases hi : I.Nonempty
  · have child (x : V) : ∃ y, x ∈ I → y ≠ c ∧ p y = x := by
      by_cases hx : x ∈ I
      · obtain ⟨y,hy⟩ := ((memI x).mp hx).2
        exact ⟨y,fun _ => hy⟩
      · exact ⟨c,fun h => (hx h).elim⟩
    choose q hq using child
    have inj : Set.InjOn q I := by
      intro x hx y hy he
      exact (hq _ hx).2.symm.trans ((congrArg p he).trans (hq _ hy).2)
    have depth (x : V) (hx : x ∈ I) : d (q x) = d x + 1 := by
      have h := (hp _ (hq _ hx).1).2
      rwa [(hq _ hx).2] at h
    have positive (x : V) (hx : x ∈ I) : 0 < d x :=
      (hc x c).pos_dist_of_ne ((memI x).mp hx).1
    let A := I.filter fun x => d x = 1
    have dis : Disjoint A (I.image q) := by
      apply disjoint_left.mpr
      intro z hz hzq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hzq
      have := (mem_filter.mp hz).2
      change d (q x) = 1 at this
      have := depth x hx
      have := positive x hx
      omega
    have pay (x : V) (hx : x ∈ I) : 3 ≤ (if d x = 1 then d x else 0) + d (q x) := by
      have := depth x hx
      have := positive x hx
      split_ifs <;> omega
    have cost := sum_le_sum pay
    rw [sum_add_distrib, ← Finset.sum_filter] at cost
    change (∑ _ ∈ I, 3) ≤ (∑ x ∈ A, d x) + ∑ x ∈ I, d (q x) at cost
    rw [← sum_image (f := d) inj, ← sum_union dis] at cost
    have upper := Finset.sum_le_univ_sum_of_nonneg (s := A ∪ I.image q)
      (f := d) (fun _ => Nat.zero_le _)
    have hbudget : 3 * I.card ≤ transmission G c := by
      simpa [Nat.mul_comm,transmission,d] using cost.trans upper
    obtain ⟨z,hz,hmin⟩ := I.exists_min_image d hi
    have pzc : p z = c := by
      by_contra hh
      have hpar := hp z ((memI _).mp hz).1
      have hmem : p z ∈ I := (memI _).mpr ⟨hh,z,((memI _).mp hz).1,rfl⟩
      have h := hmin _ hmem
      change G.dist z c ≤ G.dist (p z) c at h
      omega
    have hzc : G.Adj z c := pzc ▸ (hp z ((memI _).mp hz).1).1
    refine ⟨insert c I, ?_, ?_⟩
    · intro v
      by_cases hv : v = c
      · subst v; exact ⟨z,mem_insert_of_mem hz,hzc.symm⟩
      · have hin : p v ∈ insert c I := by
          by_cases hpc : p v = c
          · exact mem_insert.mpr (Or.inl hpc)
          · exact mem_insert_of_mem ((memI _).mpr ⟨hpc,v,hv,rfl⟩)
        exact ⟨p v,hin,(hp v hv).1⟩
    · have hle := card_insert_le c I
      omega
  · obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card hn c
    have all {v : V} (hv : v ≠ c) : G.Adj v c := by
      have he : p v = c := Classical.byContradiction fun hh =>
        hi ⟨_, (memI _).mpr ⟨hh,v,hv,rfl⟩⟩
      exact he ▸ (hp v hv).1
    have hpos := (hc w c).pos_dist_of_ne hw
    have hsum : G.dist w c ≤ transmission G c :=
      Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ w)
    refine ⟨{c,w}, ?_, ?_⟩
    · intro v
      by_cases hv : v = c
      · subst v; exact ⟨w,by simp,(all hw).symm⟩
      · exact ⟨c,by simp,all hv⟩
    · rw [card_pair hw.symm]; omega

theorem conjecture_310 (hc : G.Connected) (hn : 2 < Fintype.card V) (c : V)
    (_hcmin : ∀ v, transmission G c ≤ transmission G v) (t : ℕ)
    (ht : (∃ D, Total G D ∧ D.card = t) ∧ ∀ D, Total G D → t ≤ D.card) :
    t ≤ 1 + (transmission G c + 2) / 3 := by
  obtain ⟨D,hD,hk⟩ := root_bound G hc (by omega) c
  exact (ht.2 D hD).trans hk

end
end Autoproofs.Transmission
