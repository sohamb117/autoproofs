import proofs.LogRank.SignedBlockIsolation

/-! Encode each unit of the absolute change in one block by its own
threshold witness. Each witness specifies a local row pattern and a
threshold that can be tested from the column alone. -/

namespace LogRank.SignedBlockThreshold

open Finset SignedPivot

variable {X Y I : Type*} [Fintype I] {T : I→Type*} [∀ i,Fintype (T i)]

/-- At most K witness labels per row pattern suffice when each absolute
block change is bounded by K. -/
theorem threshold (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (K : ℕ)
    (bound : ∀ x y i,(H i (pat i x) y-H i (pat i base) y).natAbs≤K) :
    ∃ (A : ((Σ i,T i) × Fin K)→X→Bool) (B : ((Σ i,T i) × Fin K)→Y→Bool),
      ∀ x y,(hits A B x y).card=∑ i,(H i (pat i x) y-H i (pat i base) y).natAbs := by
  classical
  let d (i) (t : T i) (y : Y) := (H i t y-H i (pat i base) y).natAbs
  let A (p : (Σ i,T i) × Fin K) (x : X) := decide (pat p.1.1 x=p.1.2)
  let B (p : (Σ i,T i) × Fin K) (y : Y) := decide (p.2.val<d p.1.1 p.1.2 y)
  refine ⟨A,B,?_⟩
  intro x y
  have total (i : I) :
      (∑ t : T i,∑ k : Fin K,if A (⟨i,t⟩,k) x=true ∧ B (⟨i,t⟩,k) y=true then (1:ℕ) else 0) =
        d i (pat i x) y := by
    rw [Finset.sum_eq_single (pat i x)]
    · have count := Fintype.card_fin_lt_of_le (bound x y i)
      rw [Fintype.card_subtype] at count
      simpa only [A,B,decide_true,decide_eq_true_eq,true_and,Finset.sum_boole,Nat.cast_id] using count
    · intro t _ other
      simp [A,Ne.symm other]
    · simp
  calc
    _ = ∑ p : (Σ i,T i) × Fin K,if A p x=true ∧ B p y=true then (1:ℕ) else 0 := by
      simp only [hits,Finset.sum_boole,Nat.cast_id]
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun i _ ↦ total i)

/-- A bound on the total absolute change implies the coordinate bound
for the same threshold encoding. -/
theorem encode (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (K : ℕ)
    (bound : ∀ x y,(∑ i,(H i (pat i x) y-H i (pat i base) y).natAbs)≤K) :
    ∃ (A : ((Σ i,T i) × Fin K)→X→Bool) (B : ((Σ i,T i) × Fin K)→Y→Bool),
      ∀ x y,(hits A B x y).card=∑ i,(H i (pat i x) y-H i (pat i base) y).natAbs := by
  apply threshold base pat H K
  intro x y i
  exact (Finset.single_le_sum (f:=fun i ↦ (H i (pat i x) y-H i (pat i base) y).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (bound x y)

end LogRank.SignedBlockThreshold
