import proofs.Antihydra.GenerationExtinction
import proofs.Antihydra.GenerationDrift
import proofs.Antihydra.SeedMillion

namespace Antihydra.GenerationExcursion

open GenerationExtinction GenerationDrift MahlerQuarter

/-- Begin the breadth-first generations at any certified ordinary-time checkpoint. -/
def clock (T : ℕ) : ℕ → ℕ
  | 0 => T
  | k+1 => edge (clock T k)

def population (T k : ℕ) := clock T (k+1)-clock T k

def count (T k : ℕ) := evens (clock T (k+1))-evens (clock T k)

private theorem even_mono : Monotone evens := by
  apply monotone_nat_of_le_succ
  intro n
  rw [evens_step]
  omega

private theorem edge_mono : Monotone edge := by
  intro a b le
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (even_mono le)) _

private theorem moves {T : ℕ} (start : T≤edge T) (k : ℕ) : clock T k≤clock T (k+1) := by
  induction k with
  | zero => exact start
  | succ k ih => exact edge_mono ih

theorem offspring {T : ℕ} (start : T≤edge T) (k : ℕ) : population T (k+1)=3*count T k := by
  have le := even_mono (moves start k)
  change 3*evens (clock T (k+1))+1-(3*evens (clock T k)+1)=3*(evens (clock T (k+1))-evens (clock T k))
  omega

private theorem safe_before {T : ℕ} (safe : ¬haltedBy T 8) {k m : ℕ} (lt : m<clock T k) :
    0≤credit m 8 := by
  induction k with
  | zero => exact le_of_not_gt (fun bad => safe ⟨m,le_of_lt lt,bad⟩)
  | succ k ih =>
    by_cases early : m<clock T k
    · exact ih early
    · have le := even_mono (show clock T k≤m by omega)
      change m<3*evens (clock T k)+1 at lt
      rw [credit_eq_evens]
      omega

private theorem fixed {T : ℕ} (safe : ¬haltedBy T 8)
    (halt : ∃ n, haltedBy n 8) : ∃ j, population T j=0 := by
  by_contra none
  obtain ⟨_,n,_,bad⟩ := halt
  have grows (k : ℕ) : k≤clock T k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have pos : population T k≠0 := fun eq => none ⟨k,eq⟩
      unfold population at pos
      omega
  have good := safe_before safe (k:=n+1) (m:=n) (by have := grows (n+1); omega)
  omega

/-- Halting after a safe checkpoint requires a single true generation of at
least its initial size whose offspring total has dropped below that initial
size. Both its position and its length come from the genuine orbit. -/
theorem first_drop {T : ℕ} (safe : ¬haltedBy T 8) (halt : ∃ n, haltedBy n 8) :
    ∃ j, population T 0≤population T j ∧ 3*count T j<population T 0 := by
  classical
  have bank := credit_eq_evens T
  have pos : 0≤credit T 8 := le_of_not_gt (fun bad => safe ⟨T,le_rfl,bad⟩)
  have live : T<edge T := by unfold edge; omega
  have initial : 0<population T 0 := Nat.sub_pos_of_lt live
  obtain ⟨i,zero⟩ := fixed safe halt
  let ex : ∃ i, population T i<population T 0 := ⟨i,by omega⟩
  let l := Nat.find ex
  have small : population T l<population T 0 := Nat.find_spec ex
  have nz : l≠0 := by intro eq; rw [eq] at small; omega
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have prev := Nat.find_min ex (m:=j) (show j < l by omega)
  change ¬population T j<population T 0 at prev
  rw [eq,offspring live.le] at small
  exact ⟨j,by omega,small⟩

/-- The same generation has a deterministic square-root-normalized deficit.
No probability model is used. -/
theorem deficit {T : ℕ} (safe : ¬haltedBy T 8) (halt : ∃ n, haltedBy n 8) :
    ∃ j, population T 0≤population T j ∧ 3*count T j<population T 0 ∧
      population T 0*population T j < 9*(population T j-2*count T j)^2 := by
  obtain ⟨j,large,shrinks⟩ := first_drop safe halt
  let L := population T j
  let m := count T j
  change population T 0≤L at large
  change 3*m<population T 0 at shrinks
  have sharp : L<3*(L-2*m) := by omega
  have sq := pow_lt_pow_left₀ sharp (Nat.zero_le _) (by decide : 2≠0)
  have mul := Nat.mul_le_mul_right L large
  refine ⟨j,large,shrinks,?_⟩
  change population T 0*L < 9*(L-2*m)^2
  calc population T 0*L ≤ L*L := mul
    _ = L^2 := by ring
    _ < (3*(L-2*m))^2 := sq
    _ = 9*(L-2*m)^2 := by ring

private theorem initial_population {T w : ℕ} (val : credit T 8=(w:ℤ)) : population T 0=w+1 := by
  rw [credit_eq_evens] at val
  change 3*evens T+1-T=w+1
  omega

/-- A genuine fully kernel-checked future obstruction from the 2^20 checkpoint. -/
theorem million_obstruction (halt : ∃ n, haltedBy n 8) :
    ∃ j, 522585≤population 1048576 j ∧ count 1048576 j≤174194 := by
  obtain ⟨j,large,shrinks⟩ := first_drop SeedMillion.summary.1 halt
  have start : population 1048576 0=522585 := initial_population (w:=522584) SeedMillion.summary.2
  exact ⟨j,by omega,by omega⟩

/-- The previously published billion-round replay supplies these two finite
integer premises. Lean proves the resulting restriction on a future failure. -/
theorem billion_obstruction (safe : ¬haltedBy 1073741824 8)
    (bank : credit 1073741824 8=536880530) (halt : ∃ n, haltedBy n 8) :
    ∃ j, 536880531≤population 1073741824 j ∧ count 1073741824 j≤178960176 := by
  obtain ⟨j,large,shrinks⟩ := first_drop safe halt
  have start : population 1073741824 0=536880531 := initial_population (w:=536880530) bank
  exact ⟨j,by omega,by omega⟩

#print axioms first_drop
#print axioms deficit
#print axioms million_obstruction
#print axioms billion_obstruction

end Antihydra.GenerationExcursion
