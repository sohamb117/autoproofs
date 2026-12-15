import proofs.Antihydra.AcceleratedNeighbor
import proofs.Antihydra.AcceleratedFoldCRT

namespace Antihydra.AcceleratedNeighborOrbit

open Finset AcceleratedFold AcceleratedDouble AcceleratedNeighbor OrbitWindow

def actual (s d : ℕ) : Word (2*d+2) := fun i =>
  ⟨digit (s+i),by unfold digit; cases (height (s+i) 8%2 == 0) <;> decide⟩

theorem bit_actual {s d i : ℕ} (hi : i<2*d+2) : bit (actual s d) i=digit (s+i) := by
  simp [bit,actual,hi]

theorem short_actual (s d : ℕ) : short (actual s d)=profile s d := by
  funext i
  have hi := i.isLt
  simp only [short,profile,bit_actual (by omega : i.val<2*d+2),
    bit_actual (by omega : d+i.val<2*d+2),Nat.add_assoc]

theorem long_actual (s d : ℕ) : long (actual s d)=profile s (d+1) := by
  funext i
  have hi := i.isLt
  simp only [long,profile,bit_actual (by omega : i.val<2*d+2),
    bit_actual (by omega : d+1+i.val<2*d+2),Nat.add_assoc,
    bit_actual (by omega : d+(1+i.val)<2*d+2)]

theorem actual_weight (s d : ℕ) : evens (s+(2*d+2))=evens s+weight (actual s d) := by
  rw [←long_total,long_actual,show 2*d+2=2*(d+1) by omega,profile_count]

def orbitPair (s d : ℕ) :=
  (endpointResidue s d%modulus d,endpointResidue s (d+1)%modulus (d+1))

theorem code_actual (s d : ℕ) : code (actual s d)=orbitPair s d := by
  unfold code orbitPair
  rw [short_actual,long_actual]
  exact Prod.ext (profile_congruence s d) (profile_congruence s (d+1))

/-- Admissible pairs after fixing the first k parity bits from the actual window. -/
def anchored (s d t k : ℕ) :=
  (sparse d t).filter (fun w => ∀ i ∈ range k, bit w i=digit (s+i))

def candidates (s d t k : ℕ) := (anchored s d t k).image code

theorem candidates_card {s d t k : ℕ} (ht : t<d) :
    (candidates s d t k).card = (anchored s d t k).card :=
  card_image_of_injOn ((sparse_injective ht).mono (show ↑(anchored s d t k)⊆↑(sparse d t)
    from fun _ h => (mem_filter.mp h).1))

theorem low_mem {s d t k : ℕ} (hk : k≤2*d+2)
    (low : evens (s+(2*d+2))≤evens s+t) : orbitPair s d ∈ candidates s d t k := by
  apply mem_image.mpr
  refine ⟨actual s d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,code_actual s d⟩
  · have := actual_weight s d; omega
  · intro i hi
    exact bit_actual (lt_of_lt_of_le (mem_range.mp hi) hk)

/-- One compatible-residue exclusion forces another even height beyond the proposed quota. -/
theorem gain_of_exclusion {s d t k : ℕ} (hk : k≤2*d+2)
    (exclude : orbitPair s d ∉ candidates s d t k) :
    evens s+t<evens (s+(2*d+2)) := by
  by_contra! h
  exact exclude (low_mem hk h)

private theorem nondecreasing : Monotone evens := by
  apply monotone_nat_of_le_succ
  intro n
  rw [evens]
  omega

/-- A failing prefix must give a low-weight compatible residue pair at
    every eligible shorter scale, including all known leading parity bits. -/
theorem failure_all_scales {N : ℕ} (bad : 3*evens N<N) (d k : ℕ)
    (lo : N≤3*d) (hi : 2*d+2≤N) (anchor : k≤2*d+2) :
    (N-1)/3<d ∧ orbitPair 0 d ∈ candidates 0 d ((N-1)/3) k := by
  refine ⟨by omega,low_mem anchor ?_⟩
  have := nondecreasing hi
  simp only [Nat.zero_add]
  change evens (2*d+2) ≤ 0+(N-1)/3
  omega

theorem safe_of_exclusion {N d k : ℕ} (lo : N≤3*d) (hi : 2*d+2≤N)
    (anchor : k≤2*d+2) (exclude : orbitPair 0 d ∉ candidates 0 d ((N-1)/3) k) :
    N≤3*evens N := by
  by_contra! bad
  exact exclude (failure_all_scales bad d k lo hi anchor).2

#print axioms failure_all_scales
#print axioms safe_of_exclusion

end Antihydra.AcceleratedNeighborOrbit
