import conjectures.EccentricityDomination.Atlas.N5
import Mathlib.Logic.Equiv.Fin.Basic

namespace Autoproofs.Extension
open SmallGraphs

def tag : Fin 6 ≃ Option (Fin 5) := finSuccEquiv' (Fin.last 5)

def attached (H : SimpleGraph (Fin 5)) (S : Finset (Fin 5)) : SimpleGraph (Option (Fin 5)) where
  Adj
    | none, none => False
    | some x, some y => H.Adj x y
    | none, some y => y ∈ S
    | some x, none => x ∈ S
  symm a b h := by cases a <;> cases b <;> first | exact h | exact H.symm h
  loopless a := by cases a <;> first | exact id | exact H.loopless _

def extGraph (i : Nat) (S : Finset (Fin 5)) : SimpleGraph (Fin 6) :=
  (attached (graph 5 (Atlas.N5.rep i)) S).comap tag

instance (i : Nat) (S : Finset (Fin 5)) : DecidableRel (extGraph i S).Adj := fun x y => by
  change Decidable ((attached (graph 5 (Atlas.N5.rep i)) S).Adj (tag x) (tag y))
  cases tag x <;> cases tag y
  · exact inferInstanceAs (Decidable False)
  · exact inferInstanceAs (Decidable (_ ∈ S))
  · exact inferInstanceAs (Decidable (_ ∈ S))
  · exact inferInstanceAs (Decidable ((graph 5 (Atlas.N5.rep i)).Adj _ _))

theorem allSix (h : ∀ i : Fin 34, ∀ S : Finset (Fin 5), Claim (extGraph i S))
    (G : SimpleGraph (Fin 6)) : Claim G := by
  classical
  let old (v : Fin 5) := tag.symm (some v)
  let c := tag.symm none
  let core := G.comap old
  obtain ⟨i,⟨e⟩⟩ := Atlas.N5.classify core
  let S := Finset.univ.filter (fun x : Fin 5 => G.Adj c (old (e.symm x)))
  let opt : Option (Fin 5) ≃ Option (Fin 5) := e.toEquiv.optionCongr
  let eqv := (tag.trans opt).trans tag.symm
  let iso : G ≃g extGraph i S := {
    toEquiv := eqv
    map_rel_iff' := by
      intro a b
      obtain ⟨u,rfl⟩ := tag.symm.surjective a
      obtain ⟨v,rfl⟩ := tag.symm.surjective b
      change (attached (graph 5 (Atlas.N5.rep i)) S).Adj
        (tag (eqv (tag.symm u))) (tag (eqv (tag.symm v))) ↔ _
      simp only [eqv,Equiv.trans_apply,Equiv.apply_symm_apply]
      cases u with
      | none =>
        cases v with
        | none => exact ⟨False.elim, G.loopless _⟩
        | some y =>
          change (e y ∈ S) ↔ G.Adj c (old y)
          simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
          rw [show e.symm (e y) = y from e.left_inv y]
      | some x =>
        cases v with
        | none =>
          change (e x ∈ S) ↔ G.Adj (old x) c
          simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
          rw [show e.symm (e x) = x from e.left_inv x]
          exact G.adj_comm _ _
        | some y => exact e.map_rel_iff }
  exact claimIso iso (h i S)

end Autoproofs.Extension
