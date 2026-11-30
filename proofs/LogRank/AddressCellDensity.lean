import proofs.LogRank.HereditaryParameters
import Mathlib.Data.Fintype.BigOperators

/-! Counting cells of labelled finite words. Every position which misses a
symbol reduces the number of choices at that position by at least one. -/

namespace LogRank.AddressCellDensity

variable {I J Q : Type*} [Fintype I] [Fintype J] [Fintype Q]

/-- If every position misses a symbol, encode each word in the product
of the reduced alphabets, keeping its first label. -/
theorem missing_symbol_bound (A : Finset (I × (J → Q)))
    (missing : ∀ j, ∃ q, ∀ x ∈ A, x.2 j ≠ q) :
    A.card ≤ Fintype.card I * (Fintype.card Q-1)^(Fintype.card J) := by
  classical
  choose miss hm using missing
  let S (j : J) := Finset.univ.erase (miss j)
  let enc (x : A) : I × ((j : J) → S j) :=
    (x.val.1, fun j ↦ ⟨x.val.2 j, Finset.mem_erase.mpr ⟨hm j _ x.property,Finset.mem_univ _⟩⟩)
  have inj : Function.Injective enc := by
    intro x y eqn
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun v : I × ((j : J) → S j) ↦ v.1) eqn
    · funext j
      exact congrArg (fun v : I × ((j : J) → S j) ↦ (v.2 j).val) eqn
  have size (j : J) : Fintype.card (S j) = Fintype.card Q-1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simpa [Fintype.card_prod, Fintype.card_pi, size] using Fintype.card_le_of_injective enc inj

/-- A cell larger than the missing-symbol bound realizes the entire alphabet
at a single position. -/
theorem full_position_of_large (A : Finset (I × (J → Q)))
    (hlarge : Fintype.card I * (Fintype.card Q-1)^Fintype.card J < A.card) :
    ∃ j, ∀ q, ∃ x ∈ A, x.2 j = q := by
  classical
  by_contra! missing
  exact (not_le_of_gt hlarge) (missing_symbol_bound A missing)

omit [Fintype I] in
/-- Bounding the first labels by those actually seen in the cell. -/
theorem first_projection_bound [DecidableEq I] (A : Finset (I × (J → Q))) :
    A.card ≤ (A.image Prod.fst).card * (Fintype.card Q)^Fintype.card J := by
  classical
  let enc (x : A) : (A.image Prod.fst) × (J → Q) :=
    (⟨x.val.1,Finset.mem_image_of_mem Prod.fst x.property⟩, x.val.2)
  have inj : Function.Injective enc := by
    intro x y eqn
    exact Subtype.ext (congrArg (fun p : (A.image Prod.fst) × (J → Q) ↦ (p.1.val,p.2)) eqn)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe] using Fintype.card_le_of_injective enc inj

private theorem two_terms (a n : ℕ) : a^(n+1)+(n+1)*a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a^(n+1+1)+(n+1+1)*a^(n+1)
          ≤ a^(n+1+1)+(n+1+1)*a^(n+1)+(n+1)*a^n := Nat.le_add_right _ _
         _ = (a^(n+1)+(n+1)*a^n)*(a+1) := by rw [pow_succ a (n+1), pow_succ a n]; ring
         _ ≤ (a+1)^(n+1+1) := by rw [pow_succ (a+1) (n+1)]; exact Nat.mul_le_mul_right _ ih

/-- Removing one symbol at each of dn positions loses a factor larger than
2^n when the alphabet has d ≥ 2 symbols. -/
theorem density_power_gap (d n : ℕ) (hd : 2 ≤ d) (hn : 0 < n) :
    2^n*(d-1)^(d*n) < d^(d*n) := by
  let a := d-1
  have eqn : d = a+1 := by dsimp [a]; omega
  have pos : 0 < a := by omega
  have gap : 2*a^(a+1) < (a+1)^(a+1) := by
    apply lt_of_lt_of_le _ (two_terms a a)
    rw [pow_succ]
    nlinarith [Nat.pow_pos pos (n := a)]
  change 2^n*a^(d*n) < d^(d*n)
  rw [eqn, pow_mul a, pow_mul (a+1), ← mul_pow]
  exact Nat.pow_lt_pow_left gap hn.ne'

/-- A cell of relative density at least 2^(-n) retains many first labels
and realizes the full alphabet at one of its positions. -/
theorem dense_cell_properties [Nonempty I] [DecidableEq I]
    (A : Finset (I × (J → Q))) (n : ℕ) (hn : 0 < n) (hd : 2 ≤ Fintype.card Q)
    (hlen : Fintype.card Q * n ≤ Fintype.card J)
    (dense : Fintype.card I * (Fintype.card Q)^Fintype.card J ≤ 2^n*A.card) :
    Fintype.card I ≤ 2^n*(A.image Prod.fst).card ∧ ∃ j, ∀ q, ∃ x ∈ A, x.2 j = q := by
  let d := Fintype.card Q
  let len := Fintype.card J
  have dpos : 0 < d := by dsimp [d]; omega
  have gap : 2^n*(d-1)^len < d^len := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show d*n ≤ len from hlen)
    rw [hk, pow_add, pow_add]
    calc 2^n * ((d-1)^(d*n)*(d-1)^k) = (2^n*(d-1)^(d*n))*(d-1)^k := by rw [mul_assoc]
         _ < d^(d*n)*(d-1)^k := Nat.mul_lt_mul_of_pos_right (density_power_gap d n hd hn)
           (Nat.pow_pos (by dsimp [d]; omega))
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le d 1) _)
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := d^len) _ (Nat.pow_pos dpos)
    calc Fintype.card I*d^len ≤ 2^n*A.card := dense
         _ ≤ 2^n*((A.image Prod.fst).card*d^len) := Nat.mul_le_mul_left _ (first_projection_bound A)
         _ = _ := by rw [mul_assoc]
  · apply full_position_of_large A
    apply lt_of_not_ge
    intro small
    have bad := dense.trans (Nat.mul_le_mul_left _ small)
    have contradiction : 2^n*(Fintype.card I*(d-1)^len) < Fintype.card I*d^len := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left gap Fintype.card_pos
    exact (not_lt_of_ge bad) contradiction

/-- A cover by at most 2^n labels must have a member large enough to pay
for the total population, allowing overlaps and unused labels. -/
theorem exists_dense_member {V K : Type*} [Fintype K] (n : ℕ) (S : Finset V)
    (C : K → Finset V) (hS : S.Nonempty) (hJ : Fintype.card K ≤ 2^n)
    (cover : ∀ x ∈ S, ∃ k, x ∈ C k) : ∃ k, S.card ≤ 2^n*(C k).card := by
  classical
  obtain ⟨x,hx⟩ := hS
  obtain ⟨k,_⟩ := cover x hx
  obtain ⟨j,_,largest⟩ := Finset.exists_max_image Finset.univ (fun v ↦ (C v).card)
    (show (Finset.univ : Finset K).Nonempty from ⟨k,Finset.mem_univ _⟩)
  refine ⟨j,?_⟩
  have hc : S ⊆ Finset.univ.biUnion C := by
    intro y hy
    obtain ⟨i,hi⟩ := cover y hy
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
  calc S.card ≤ (Finset.univ.biUnion C).card := Finset.card_le_card hc
       _ ≤ Finset.univ.card * (C j).card := Finset.card_biUnion_le_card_mul _ _ _ largest
       _ ≤ 2^n * (C j).card := Nat.mul_le_mul_right _ (by simpa using hJ)

end LogRank.AddressCellDensity
