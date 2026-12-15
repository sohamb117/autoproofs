import proofs.LogRank.DensePrimeProtocol

/-! Distinct sufficiently large primes consume several bits of the same
determinant budget. A free threshold gives an explicit refinement of the
number of simultaneously deficient prime characteristics. -/

namespace LogRank.DensePrimePopulation

open Matrix RankCutProtocol RankWidthDrop DensePrimeProtocol

/-- At most 2^u distinct natural labels lie below the threshold. Every
remaining prime contributes at least u bits to the determinant charge. -/
theorem matrix_card {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y, M x y=0 ∨ M x y=1) (s : ℕ) (full : (M.map (Int.castRingHom ℝ)).rank=s)
    (hs : 0<s) (q d u : ℕ) (hu : 0<u) (size : s ≤ 2^d) (E : Finset ℕ)
    (prime : ∀ p ∈ E,p.Prime)
    (lose : ∀ p ∈ E, s ≤ 2*q*(s-(M.map (Int.castRingHom (ZMod p))).rank)) :
    E.card ≤ 2^u + (2*q*d)/u := by
  let small := E.filter (· < 2^u)
  let large := E \ small
  have upper : small.card ≤ 2^u := by
    rw [← Finset.card_range (2^u)]
    exact Finset.card_le_card (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have inside : large ⊆ E := Finset.sdiff_subset
  have lower (p : ℕ) (hp : p∈large) : 2^u ≤ p :=
    Nat.le_of_not_gt (fun h ↦ (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨inside hp,h⟩))
  have charge := DensePrimePacking.matrix_charge M binary s full hs q d size large
    (fun p hp ↦ prime p (inside hp)) (fun p hp ↦ lose p (inside hp)) (fun _ ↦ u) lower
  have count : large.card ≤ 2*q*d/u := (Nat.le_div_iff_mul_le hu).mpr (by simpa using charge)
  have eqn := Finset.card_sdiff_add_card_eq_card (show small ⊆ E from Finset.filter_subset ..)
  change large.card+small.card=E.card at eqn
  omega

/-- Packing bound on prime labels of one communication rectangle. -/
theorem section_card {X Y : Type*} (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (q d u : ℕ) (hu : 0<u) (pos : 0<rk ℝ M P Q)
    (size : rk ℝ M P Q≤2^d) (E : Finset Nat.Primes)
    (lose : ∀ p∈E, rk ℝ M P Q ≤ 2*q*(rk ℝ M P Q-primeRank p M P Q)) :
    E.card ≤ 2^u+(2*q*d)/u := by
  let A := sectionMatrix M P Q
  let vals := E.map (Function.Embedding.subtype (fun p : ℕ ↦ p.Prime))
  have prime (p : ℕ) (hp : p∈vals) : p.Prime := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hp
    exact k.property
  have lost (p : ℕ) (hp : p∈vals) : rk ℝ M P Q ≤ 2*q*(rk ℝ M P Q-(A.map (Int.castRingHom (ZMod p))).rank) := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hp
    exact lose k hk
  have cap := matrix_card A (fun x y ↦ binary x.val y.val) _ rfl pos q d u hu size vals prime lost
  simpa only [vals,Finset.card_map] using cap

/-- Once the threshold is at most the square root of the rank bit
length, both contributions fit one inverse-threshold bound. -/
theorem population_le (q d u : ℕ) (hu : 0<u) (small : 2^(2*u) ≤ d) :
    2^u+(2*q*d)/u ≤ ((2*q+1)*d)/u := by
  have square : 2^u * 2^u ≤ d := by
    simpa only [two_mul,pow_add] using small
  have cost := (Nat.mul_le_mul_left (2^u) (Nat.lt_two_pow_self (n:=u)).le).trans square
  have floor := Nat.div_mul_le_self (2*q*d) u
  apply (Nat.le_div_iff_mul_le hu).mpr
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add cost floor |>.trans_eq (Nat.add_comm ..)

/-- Half the binary logarithm of the rank bit length. -/
def threshold (d : ℕ) := d.log2/2

theorem threshold_bounds (d : ℕ) (hd : 4≤d) :
    0<threshold d ∧ 2^(2*threshold d)≤d ∧ d.log2≤3*threshold d := by
  have lo : 2≤d.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hd)
  have cut : 2*threshold d≤d.log2 := by dsimp only [threshold]; omega
  have hi := (Nat.pow_le_pow_right (by decide : 0<2) cut).trans (Nat.log2_self_le (by omega))
  dsimp only [threshold] at *
  exact ⟨by omega,hi,by omega⟩

/-- For the default threshold, the number of successful rank hits times
log₂ d is bounded by an explicit quadratic polynomial in d. -/
theorem depth_log_bound (q d : ℕ) (hq : 0<q) (hd : 4≤d) :
    d.log2 * ((2*q*(d+1))*(2^(threshold d)+(2*q*d)/(threshold d)+1)) ≤
      20*q*q*d*(d+1) := by
  let u := threshold d
  let B := 2^u+(2*q*d)/u
  obtain ⟨hu,small,hlog⟩ := threshold_bounds d hd
  have budget : B*u≤(2*q+1)*d := (Nat.le_div_iff_mul_le hu).mp (population_le q d u hu small)
  have bound : d.log2 * B ≤ 3*((2*q+1)*d) := by
    calc
      d.log2 * B ≤ (3*u)*B := Nat.mul_le_mul_right _ hlog
      _ = 3*(B*u) := by ring
      _ ≤ 3*((2*q+1)*d) := Nat.mul_le_mul_left _ budget
  have linear : d ≤ q*d := by simpa using (Nat.mul_le_mul_right d hq)
  have hcap : d.log2*(B+1) ≤ 10*q*d := by
    rw [Nat.mul_add,Nat.mul_one]
    nlinarith [Nat.log2_le_self d]
  calc
    _ = (2*q*(d+1))*(d.log2*(B+1)) := by change d.log2*((2*q*(d+1))*(B+1))=_; ring
    _ ≤ (2*q*(d+1))*(10*q*d) := Nat.mul_le_mul_left _ hcap
    _ = _ := by ring

end LogRank.DensePrimePopulation
