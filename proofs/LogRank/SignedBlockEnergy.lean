import proofs.LogRank.SignedBlockMasks
import proofs.LogRank.SignedBlockThreshold

/-! A bound on the average squared centered hybrid output controls the
total unsigned size of all integral block changes, even when individual
hybrids are allowed to have non-Boolean entries. -/

namespace LogRank.SignedBlockEnergy

open Finset SignedBlockMasks SignedPivot

variable {I W : Type*} [Fintype I] [Fintype W] [Nonempty W]

/-- The natural sum of the squared absolute block changes is bounded
by the mean squared centered output. -/
theorem l2 (mask : W→I→Bool) (design : Design mask) (b : ℤ) (d : I→ℤ) (K : ℕ)
    (bound : ∑ z,(2*(b+∑ i,if mask z i then d i else 0)-1)^2 ≤ (Fintype.card W:ℤ)*K) :
    ∑ i,(d i).natAbs^2≤K := by
  rw [moment mask design b d] at bound
  have pos : 0<(Fintype.card W:ℤ) := by exact_mod_cast Fintype.card_pos
  have le := (mul_le_mul_left pos).mp bound
  have squares : ∑ i,(d i)^2 ≤ (K:ℤ) := by nlinarith [sq_nonneg (2*b-1+∑ i,d i)]
  have cast : ((∑ i,(d i).natAbs^2 : ℕ):ℤ)=∑ i,(d i)^2 := by
    simp only [Nat.cast_sum,Nat.cast_pow,Int.natAbs_sq]
  exact_mod_cast (cast.trans_le squares)

/-- Integrality controls the absolute sum as well. -/
theorem l1 (mask : W→I→Bool) (design : Design mask) (b : ℤ) (d : I→ℤ) (K : ℕ)
    (bound : ∑ z,(2*(b+∑ i,if mask z i then d i else 0)-1)^2 ≤ (Fintype.card W:ℤ)*K) :
    ∑ i,(d i).natAbs≤K :=
  (Finset.sum_le_sum (fun i _ ↦ Nat.le_self_pow (by decide : 2≠0) (d i).natAbs)).trans
    (l2 mask design b d K bound)

variable {X Y : Type*} {T : I→Type*} [∀ i,Fintype (T i)]

/-- The centered second-moment bound yields an exact positive
threshold count, with at most K simultaneously active witnesses. -/
theorem encoded (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (b : Y→ℤ)
    (mask : X→W→I→Bool) (design : ∀ x,Design (mask x)) (K : ℕ)
    (bound : ∀ x y,∑ z,(2*(b y+∑ i,if mask x z i then H i (pat i x) y-H i (pat i base) y else 0)-1)^2
      ≤ (Fintype.card W:ℤ)*K) :
    ∃ (A : ((Σ i,T i) × Fin K)→X→Bool) (B : ((Σ i,T i) × Fin K)→Y→Bool),
      ∀ x y,(hits A B x y).card=∑ i,(H i (pat i x) y-H i (pat i base) y).natAbs ∧
        (hits A B x y).card≤K := by
  have total (x : X) (y : Y) := l1 (mask x) (design x) (b y)
    (fun i ↦ H i (pat i x) y-H i (pat i base) y) K (bound x y)
  obtain ⟨A,B,exactCount⟩ := SignedBlockThreshold.encode base pat H K total
  exact ⟨A,B,fun x y ↦ ⟨exactCount x y,(exactCount x y).trans_le (total x y)⟩⟩

/-- The number of witness labels can be tightened to floor(sqrt K)
times the sum of the local pattern counts. -/
theorem encoded_sqrt (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (b : Y→ℤ)
    (mask : X→W→I→Bool) (design : ∀ x,Design (mask x)) (K : ℕ)
    (bound : ∀ x y,∑ z,(2*(b y+∑ i,if mask x z i then H i (pat i x) y-H i (pat i base) y else 0)-1)^2
      ≤ (Fintype.card W:ℤ)*K) :
    ∃ (A : ((Σ i,T i) × Fin (Nat.sqrt K))→X→Bool) (B : ((Σ i,T i) × Fin (Nat.sqrt K))→Y→Bool),
      ∀ x y,(hits A B x y).card=∑ i,(H i (pat i x) y-H i (pat i base) y).natAbs ∧
        (hits A B x y).card≤K := by
  let d (x : X) (y : Y) (i : I) := H i (pat i x) y-H i (pat i base) y
  have each (x : X) (y : Y) (i : I) : (d x y i).natAbs≤Nat.sqrt K := by
    apply Nat.le_sqrt'.mpr
    exact (Finset.single_le_sum (f:=fun j ↦ (d x y j).natAbs^2) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (l2 (mask x) (design x) (b y) (d x y) K (bound x y))
  obtain ⟨A,B,exactCount⟩ := SignedBlockThreshold.threshold base pat H (Nat.sqrt K) each
  exact ⟨A,B,fun x y ↦ ⟨exactCount x y,(exactCount x y).trans_le
    (l1 (mask x) (design x) (b y) (d x y) K (bound x y))⟩⟩

end LogRank.SignedBlockEnergy
