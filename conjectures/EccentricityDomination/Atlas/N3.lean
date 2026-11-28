import conjectures.EccentricityDomination.AtlasCheck

namespace Autoproofs.Atlas.N3
open Autoproofs.SmallGraphs Autoproofs.AtlasCheck
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def rep : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x3
  | 3 => 0x7
  | _ => 0

private def cut : Nat → Nat
  | 0 => 0x1
  | 1 => 0x3
  | 2 => 0x0
  | 3 => 0x0
  | _ => 0

private def metric : Nat → Nat
  | 0 => 0xff8ff8
  | 1 => 0xff83c8
  | 2 => 0x450248
  | 3 => 0x248248
  | _ => 0

private def witness : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x1
  | 3 => 0x0
  | _ => 0

private def minimum : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x2
  | 3 => 0x2
  | _ => 0

private def block (_j : Nat) : Nat :=
  0xd1104640a4291094144088
private def record (b : Nat) := (block (b/64) >>> (11*(b%64))) % 2^11
private def index (b : Nat) := record b / 2^9
private def target (b : Nat) := rep (index b)
private theorem good : ∀ i : Fin 4, Evidence 3 (graph 3 (rep i)) (cut i) (metric i) (witness i) (minimum i) := by decide +kernel
private def correct (b : Nat) := index b < 4 ∧ Orbit 3 b (target b) (record b)
private instance (b : Nat) : Decidable (correct b) := by unfold correct; infer_instance
private theorem chunk0 : ∀ t : Fin 8, correct (0 + t.val) := by decide +kernel
private theorem cover (b : Fin (2^3)) : correct b.val := by
  let q : Fin 1 := ⟨b.val / 8, by have := b.isLt; omega⟩
  let t : Fin 8 := ⟨b.val % 8, Nat.mod_lt _ (by decide)⟩
  have table (j : Fin 1) : ∀ u : Fin 8, correct (j.val * 8 + u.val) := by
    fin_cases j; exact chunk0
  have h := table q t
  have bEq : q.val * 8 + t.val = b.val := by dsimp [q,t]; omega
  rwa [bEq] at h
theorem classify (G : SimpleGraph (Fin 3)) : ∃ i : Fin 4, Nonempty (G ≃g graph 3 (rep i)) := by
  obtain ⟨b,rfl⟩ := represent (k := 3) G (by decide) (by decide)
  have h := cover b
  exact ⟨⟨_,h.1⟩,⟨isoOrbit h.2⟩⟩
theorem allGraphs (G : SimpleGraph (Fin 3)) : Claim G := by
  obtain ⟨b,rfl⟩ := represent (k := 3) G (by decide) (by decide)
  have h := cover b
  exact claimOrbit h.2 (ofEvidence (good ⟨index b,h.1⟩))

end Autoproofs.Atlas.N3
