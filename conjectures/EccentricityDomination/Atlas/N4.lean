import conjectures.EccentricityDomination.AtlasCheck

namespace Autoproofs.Atlas.N4
open Autoproofs.SmallGraphs Autoproofs.AtlasCheck
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def rep : Nat → Nat
  | 0 => 0x0
  | 1 => 0x1
  | 2 => 0x3
  | 3 => 0x7
  | 4 => 0xb
  | 5 => 0xc
  | 6 => 0xd
  | 7 => 0xf
  | 8 => 0x1e
  | 9 => 0x1f
  | 10 => 0x3f
  | _ => 0

private def cut : Nat → Nat
  | 0 => 0x1
  | 1 => 0x3
  | 2 => 0x7
  | 3 => 0x7
  | 4 => 0x0
  | 5 => 0x9
  | 6 => 0x0
  | 7 => 0x0
  | 8 => 0x0
  | 9 => 0x0
  | 10 => 0x0
  | _ => 0

private def metric : Nat → Nat
  | 0 => 0x1ffe3ffc7ff8
  | 1 => 0x1ffe3ffc1fc8
  | 2 => 0x1ffe11e81e48
  | 3 => 0x1ffe09e41e48
  | 4 => 0x91411481248
  | 5 => 0x1f9e0fe473f8
  | 6 => 0xd160a441288
  | 7 => 0x91409441248
  | 8 => 0x89409242250
  | 9 => 0x89409241248
  | 10 => 0x49209241248
  | _ => 0

private def witness : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | 4 => 0x1
  | 5 => 0x0
  | 6 => 0x2
  | 7 => 0x3
  | 8 => 0x0
  | 9 => 0x2
  | 10 => 0x0
  | _ => 0

private def minimum : Nat → Nat
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | 4 => 0x2
  | 5 => 0x0
  | 6 => 0x2
  | 7 => 0x2
  | 8 => 0x2
  | 9 => 0x2
  | 10 => 0x2
  | _ => 0

private def block (_j : Nat) : Nat :=
  0xa688921a92c2708b92d0709970d140d19642740b7443344382d062136283208b965074198650621a7458345862982099761146116443240b645824195458121a9688868874c162c274c862d034c820d1768166424681244364c854c824c112c276886650668856884688245824c812d036882611268116422688165016880688
private def record (b : Nat) := (block (b/64) >>> (16*(b%64))) % 2^16
private def index (b : Nat) := record b / 2^12
private def target (b : Nat) := rep (index b)
private theorem good : ∀ i : Fin 11, Evidence 4 (graph 4 (rep i)) (cut i) (metric i) (witness i) (minimum i) := by decide +kernel
private def correct (b : Nat) := index b < 11 ∧ Orbit 4 b (target b) (record b)
private instance (b : Nat) : Decidable (correct b) := by unfold correct; infer_instance
private theorem chunk0 : ∀ t : Fin 64, correct (0 + t.val) := by decide +kernel
private theorem cover (b : Fin (2^6)) : correct b.val := by
  let q : Fin 1 := ⟨b.val / 64, by have := b.isLt; omega⟩
  let t : Fin 64 := ⟨b.val % 64, Nat.mod_lt _ (by decide)⟩
  have table (j : Fin 1) : ∀ u : Fin 64, correct (j.val * 64 + u.val) := by
    fin_cases j; exact chunk0
  have h := table q t
  have bEq : q.val * 64 + t.val = b.val := by dsimp [q,t]; omega
  rwa [bEq] at h
theorem classify (G : SimpleGraph (Fin 4)) : ∃ i : Fin 11, Nonempty (G ≃g graph 4 (rep i)) := by
  obtain ⟨b,rfl⟩ := represent (k := 6) G (by decide) (by decide)
  have h := cover b
  exact ⟨⟨_,h.1⟩,⟨isoOrbit h.2⟩⟩
theorem allGraphs (G : SimpleGraph (Fin 4)) : Claim G := by
  obtain ⟨b,rfl⟩ := represent (k := 6) G (by decide) (by decide)
  have h := cover b
  exact claimOrbit h.2 (ofEvidence (good ⟨index b,h.1⟩))

end Autoproofs.Atlas.N4
