import conjectures.SpanningTreeLeaves.Proof
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.EquivFin

namespace Autoproofs.EvenLeaves

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def evenSet (c : V) := univ.filter fun x => G.dist x c % 2 = 0

private theorem side_bound {T : SimpleGraph V} (hT : T.IsTree) (hn : 1 < Fintype.card V)
    (S U : Finset V) (h : T.IsBipartiteWith S U) :
    2 * S.card + 1 ≤ Fintype.card V + (Leaves.leaves T).card := by
  classical
  have degpos (x : V) : 0 < T.degree x := by
    obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card hn x
    obtain ⟨p⟩ := hT.1 x w
    cases p with
    | nil => exact (hw rfl).elim
    | cons h _ => exact (T.degree_pos_iff_exists_adj x).mpr ⟨_, h⟩
  have one (x : V) (_hx : x ∈ S) :
    2 ≤ T.degree x + (if x ∈ Leaves.leaves T then 1 else 0) := by
    simp only [Leaves.leaves,mem_filter,mem_univ,true_and]
    have := degpos x
    split_ifs <;> omega
  have hs := sum_le_sum one
  rw [sum_add_distrib, isBipartiteWith_sum_degrees_eq_card_edges h] at hs
  have hleaf : (∑ x ∈ S, if x ∈ Leaves.leaves T then 1 else 0) ≤ (Leaves.leaves T).card := by
    rw [← sum_filter]
    simpa using card_le_card (show S.filter (· ∈ Leaves.leaves T) ⊆ Leaves.leaves T from
      fun _ hx => (mem_filter.mp hx).2)
  have hc := hT.card_edgeFinset
  simp only [sum_const,nsmul_eq_mul] at hs
  change S.card * 2 ≤ T.edgeFinset.card + (∑ x ∈ S, if x ∈ Leaves.leaves T then 1 else 0) at hs
  omega

theorem root_bounds (hc : G.Connected) (hn : 1 < Fintype.card V) (c : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      2 * (evenSet G c).card + 1 ≤ Fintype.card V + (Leaves.leaves T).card ∧
      2 * (evenSet G c)ᶜ.card + 1 ≤ Fintype.card V + (Leaves.leaves T).card := by
  classical
  obtain ⟨p,hp⟩ := Leaves.parentMap hc c
  let S := evenSet G c
  let B : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (x ∈ S ↔ y ∉ S)
    symm := by
      rintro x y ⟨h,h2⟩
      exact ⟨h.symm,by tauto⟩
    loopless := fun x h => G.loopless x h.1 }
  have step {x : V} (hx : x ≠ c) : B.Adj x (p x) := by
    refine ⟨(hp x hx).1,?_⟩
    simp [S,evenSet,(hp x hx).2]
    omega
  have reach (x : V) : B.Reachable x c := by
    induction k : G.dist x c using Nat.strong_induction_on generalizing x with
    | h k ih =>
      by_cases hx : x = c
      · subst x; exact Reachable.refl _
      · have hh := (hp x hx).2
        exact (step hx).reachable.trans (ih _ (by omega) _ rfl)
  letI : Nonempty V := ⟨c⟩
  have hBc : B.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  obtain ⟨T,hTB,hT⟩ := hBc.exists_isTree_le
  have bip : T.IsBipartiteWith S (Sᶜ : Finset V) := by
    constructor
    · exact Set.disjoint_left.mpr (fun x hx hy => (Finset.mem_compl.mp hy) hx)
    · intro x y h
      have he := (hTB h).2
      simp only [mem_coe,mem_compl]
      tauto
  exact ⟨T,fun _ _ he => (hTB he).1,hT,side_bound hT hn _ _ bip,side_bound hT hn _ _ bip.symm⟩

/-- Pairwise version, which implies the difference between maximum and minimum. -/
theorem conjecture_169_nontrivial (hc : G.Connected) (hn : 1 < Fintype.card V) (a b : V)
    (L : ℕ) (hL : Leaves.MaximumValue (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)
      (fun T => (Leaves.leaves T).card) L) :
    1 + (evenSet G a).card ≤ L + (evenSet G b).card := by
  obtain ⟨P,hP,hPt,h1,_⟩ := root_bounds G hc hn a
  obtain ⟨Q,hQ,hQt,_,h2⟩ := root_bounds G hc hn b
  have hp : (Leaves.leaves P).card ≤ L := hL.2 P ⟨hP,hPt⟩
  have hq : (Leaves.leaves Q).card ≤ L := hL.2 Q ⟨hQ,hQt⟩
  rw [card_compl] at h2
  have := card_le_univ (evenSet G b)
  omega

/-- With a degree-one definition of leaf, the unrestricted singleton version fails. -/
theorem singleton_exception :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
    Leaves.MaximumValue (fun T : SimpleGraph (Fin 1) => T ≤ ⊥ ∧ T.IsTree)
      (fun T => (Leaves.leaves T).card) 0 ∧
    ¬ (1 + (evenSet (⊥ : SimpleGraph (Fin 1)) 0).card ≤
      0 + (evenSet (⊥ : SimpleGraph (Fin 1)) 0).card) := by
  let B : SimpleGraph (Fin 1) := ⊥
  letI : DecidableRel B.Adj := fun _ _ => Classical.propDecidable _
  have hc : B.Connected := ⟨fun x y => by
    have h : x = y := Subsingleton.elim _ _
    exact h ▸ Reachable.refl x⟩
  have zero (x : Fin 1) : B.degree x = 0 := Nat.eq_zero_of_not_pos (fun hh => by
    obtain ⟨y,hy⟩ := (B.degree_pos_iff_exists_adj x).mp hh
    exact hy)
  have hl : (Leaves.leaves B).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have h : B.degree x = 1 := (Finset.mem_filter.mp hx).2
    rw [zero x] at h
    contradiction
  refine ⟨hc,⟨⟨B,⟨le_rfl,⟨hc,SimpleGraph.isAcyclic_bot⟩⟩,hl⟩,?_⟩,by omega⟩
  intro T ht
  have he : T = B := le_bot_iff.mp ht.1
  exact he ▸ hl.le

end
end Autoproofs.EvenLeaves
