import conjectures.EccentricityDomination.SmallGraphs
import Mathlib.Tactic.FinCases

namespace Autoproofs.AtlasCheck
open Autoproofs.SmallGraphs Finset SimpleGraph

def perm {n : Nat} (packed : Nat) (x : Fin n) : Fin n :=
  ⟨((packed >>> (3*x.val)) % 8) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

def Orbit (n b r a : Nat) : Prop :=
  (∀ x y : Fin n, perm a x = perm a y → x = y) ∧
    ∀ x y : Fin n, (graph n b).Adj x y ↔ (graph n r).Adj (perm a x) (perm a y)
instance (n b r a : Nat) : Decidable (Orbit n b r a) := by unfold Orbit; infer_instance

noncomputable def isoOrbit {n b r a} (h : Orbit n b r a) : graph n b ≃g graph n r := by
  have hi : Function.Injective (@perm n a) := fun x y he => h.1 x y he
  let e := Equiv.ofBijective (@perm n a) ⟨hi,Finite.surjective_of_injective hi⟩
  let iso : graph n b ≃g graph n r := { toEquiv := e, map_rel_iff' := (h.2 _ _).symm }
  exact iso

theorem claimOrbit {n b r a} (h : Orbit n b r a) (hr : Claim (graph n r)) : Claim (graph n b) :=
  claimIso (isoOrbit h) hr

def dval {n : Nat} (m : Nat) (x y : Fin n) :=
  (m >>> (3 * (n*x.val + y.val))) % 8

def cutSide {n : Nat} (c : Nat) (x : Fin n) : Prop := c.testBit x.val = true
instance {n} (c) (x : Fin n) : Decidable (cutSide c x) := by unfold cutSide; infer_instance

def cutValid (n : Nat) (G : SimpleGraph (Fin n)) (c : Nat) :=
  (∃ x : Fin n, cutSide c x) ∧ (∃ x : Fin n, ¬cutSide c x) ∧
  ∀ x y : Fin n, cutSide c x → G.Adj x y → cutSide c y

def metricValid (n : Nat) (G : SimpleGraph (Fin n)) (m : Nat) :=
  (∀ x : Fin n, dval m x x = 0) ∧
  (∀ x y z : Fin n, G.Adj x y → dval m x z ≤ 1 + dval m y z) ∧
  ∀ x z : Fin n, x ≠ z → ∃ y, G.Adj x y ∧ dval m y z < dval m x z

def eccentricSum (n m : Nat) :=
  ∑ x : Fin n, univ.sup (fun y : Fin n => dval m x y)

def failedInequality (n m w : Nat) := ∃ x : Fin n, x.val = w ∧
    3 * eccentricSum n m < n * ∑ y : Fin n, dval m x y

def td (n : Nat) (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) := ∀ x, ∃ y ∈ D, G.Adj x y
instance {n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (D : Finset (Fin n)) : Decidable (td n G D) := by unfold td; infer_instance

def tdCertificate (n : Nat) (G : SimpleGraph (Fin n)) (k : Nat) := ∀ D : Finset (Fin n), td n G D →
  k ≤ D.card ∧ (k < D.card → ∃ x ∈ D, td n G (D.erase x))

/-- Each representative has one of three certificates: a disconnected cut,
a certified metric violating the hypothesis, or an exact test of every total dominating set. -/
def Evidence (n : Nat) (G : SimpleGraph (Fin n)) (cut m w k : Nat) : Prop :=
  if cut ≠ 0 then cutValid n G cut
  else if k = 0 then metricValid n G m ∧ failedInequality n m w
  else tdCertificate n G k
instance (n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c) : Decidable (cutValid n G c) := by unfold cutValid; infer_instance
instance (n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m) : Decidable (metricValid n G m) := by unfold metricValid; infer_instance
instance (n m w) : Decidable (failedInequality n m w) := by unfold failedInequality; infer_instance
instance (n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k) : Decidable (tdCertificate n G k) := by unfold tdCertificate; infer_instance
instance (n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c m w k) : Decidable (Evidence n G c m w k) :=
  if hc : c ≠ 0 then decidable_of_iff (cutValid n G c) (by simp [Evidence,hc])
  else if hk : k = 0 then
    decidable_of_iff (metricValid n G m ∧ failedInequality n m w) (by simp [Evidence,hc,hk])
  else decidable_of_iff (tdCertificate n G k) (by simp [Evidence,hc,hk])

theorem ofEvidence {n G c m w k} (h : Evidence n G c m w k) : Claim G := by
  intro hc hh
  unfold Evidence at h
  split at h
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩,closed⟩ := h
    obtain ⟨p⟩ := hc x y
    have st {u v : Fin n} (q : G.Walk u v) : cutSide c u → cutSide c v := by
      induction q with
      | nil => exact id
      | cons a _ ih => exact fun ha => ih (closed _ _ ha a)
    exact (hy (st p hx)).elim
  · split at h
    · letI := hc.nonempty
      obtain ⟨⟨hd1,hd2,hd3⟩,x,_,fail⟩ := h
      have de := (Autoproofs.Distance.exactDistance G (dval m) ⟨hd1,hd2,hd3⟩).2
      have pos := hh x
      simp only [Fintype.card_fin,total,ecc,de] at pos
      exact (Nat.not_lt_of_ge pos fail).elim
    · intro D hD E hE
      have up : D.card ≤ k := by
        by_contra! hh'
        obtain ⟨v,hv,ht⟩ := (h D hD.1).2 hh'
        have sub := hD.2 _ (erase_subset _ _) ht
        exact (not_mem_erase v D) (sub hv)
      exact up.trans (h E hE).1

end Autoproofs.AtlasCheck
