import conjectures.EccentricityDomination.AtlasCheck

namespace Autoproofs.Atlas.N2
open Autoproofs.SmallGraphs Autoproofs.AtlasCheck
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def rep : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1
  | _ => 0

private def cut : Nat → Nat
  | 0 => 0x1
  | 1 => 0x0
  | _ => 0

private def metric : Nat → Nat
  | 0 => 0x1f8
  | 1 => 0x48
  | _ => 0

private def witness : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | _ => 0

private def minimum : Nat → Nat
  | 0 => 0x0
  | 1 => 0x2
  | _ => 0

private def block (_j : Nat) : Nat :=
  0x2408
private def record (b : Nat) := (block (b/64) >>> (7*(b%64))) % 2^7
private def index (b : Nat) := record b / 2^6
private def target (b : Nat) := rep (index b)
private theorem good : ∀ i : Fin 2, Evidence 2 (graph 2 (rep i)) (cut i) (metric i) (witness i) (minimum i) := by decide +kernel
private def correct (b : Nat) := index b < 2 ∧ Orbit 2 b (target b) (record b)
private instance (b : Nat) : Decidable (correct b) := by unfold correct; infer_instance
private theorem chunk0 : ∀ t : Fin 2, correct (0 + t.val) := by decide +kernel
private theorem cover (b : Fin (2^1)) : correct b.val := by
  let q : Fin 1 := ⟨b.val / 2, by have := b.isLt; omega⟩
  let t : Fin 2 := ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩
  have table (j : Fin 1) : ∀ u : Fin 2, correct (j.val * 2 + u.val) := by
    fin_cases j; exact chunk0
  have h := table q t
  have bEq : q.val * 2 + t.val = b.val := by dsimp [q,t]; omega
  rwa [bEq] at h
theorem classify (G : SimpleGraph (Fin 2)) : ∃ i : Fin 2, Nonempty (G ≃g graph 2 (rep i)) := by
  obtain ⟨b,rfl⟩ := represent (k := 1) G (by decide) (by decide)
  have h := cover b
  exact ⟨⟨_,h.1⟩,⟨isoOrbit h.2⟩⟩
theorem allGraphs (G : SimpleGraph (Fin 2)) : Claim G := by
  obtain ⟨b,rfl⟩ := represent (k := 1) G (by decide) (by decide)
  have h := cover b
  exact claimOrbit h.2 (ofEvidence (good ⟨index b,h.1⟩))

end Autoproofs.Atlas.N2
