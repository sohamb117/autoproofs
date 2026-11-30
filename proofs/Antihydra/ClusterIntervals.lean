import proofs.Antihydra.ClusterSupport

namespace Antihydra.ClusterIntervals
open Finset ClusterSupport ClusterPrefix
open private height_floor from proofs.Antihydra.Proof

/-- A genuine covering by k closed integer intervals gives a partition of
    the even times into at most k pieces with no larger total span.
    Overlaps are assigned to one interval; empty groups are discarded. -/
private theorem assign_intervals {n k : ℕ} (l r : Fin k → ℕ)
    (cover : ∀ t ∈ times n, ∃ i, l i ≤ t ∧ t ≤ r i) :
    ∃ j ≤ k, ∃ P : Partition n j, span P ≤ ∑ i, (r i - l i) := by
  classical
  let pick (t : ℕ) : Option (Fin k) :=
    if h : ∃ i, l i ≤ t ∧ t ≤ r i then some h.choose else none
  let S (i : Fin k) := (times n).filter (fun t => pick t = some i)
  let active := univ.filter (fun i => (S i).Nonempty)
  let e : Fin active.card ≃ ↥active := (active.orderIsoOfFin rfl).toEquiv
  have interval {i : Fin k} {t : ℕ} (ht : t ∈ S i) : l i ≤ t ∧ t ≤ r i := by
    have hp := (mem_filter.mp ht).2
    have h := cover t (mem_filter.mp ht).1
    have eq : h.choose = i := by simpa only [pick,dif_pos h,Option.some.injEq] using hp
    exact eq ▸ h.choose_spec
  let piece (j : Fin active.card) := S (e j).val
  have nonempty (j : Fin active.card) : (piece j).Nonempty := (mem_filter.mp (e j).property).2
  have disjoint : (Set.univ : Set (Fin active.card)).PairwiseDisjoint piece := by
    intro i _ j _ neq
    apply disjoint_left.mpr
    intro t hi hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    exact neq (e.injective (Subtype.ext (Option.some.inj (a.symm.trans b))))
  have covers : univ.biUnion piece = times n := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp hi).1
    · intro ht
      let h := cover t ht
      have hs : t ∈ S h.choose := mem_filter.mpr ⟨ht,by simp [pick,h]⟩
      let v : ↥active := ⟨h.choose,mem_filter.mpr ⟨mem_univ _,⟨t,hs⟩⟩⟩
      refine mem_biUnion.mpr ⟨e.symm v,mem_univ _,?_⟩
      simpa only [piece,Equiv.apply_symm_apply,v] using hs
  let P : Partition n active.card := ⟨piece,nonempty,disjoint,covers⟩
  refine ⟨active.card,(card_le_card (filter_subset _ _)).trans_eq (by simp),P,?_⟩
  let f (i : Fin k) := r i - l i
  have term (j : Fin active.card) :
      (piece j).max' (nonempty j)-(piece j).min' (nonempty j) ≤ f (e j).val := by
    have low := interval (i:=(e j).val) ((piece j).min'_mem (nonempty j))
    have high := interval (i:=(e j).val) ((piece j).max'_mem (nonempty j))
    dsimp [f]
    omega
  calc
    span P ≤ ∑ j, f (e j).val := sum_le_sum (fun i _ => term i)
    _ = ∑ i ∈ active, f i := by
      change (∑ j, (fun a : ↥active => f a.val) (e j)) = _
      exact (e.sum_comp (fun a : ↥active => f a.val)).trans (sum_attach _ _)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- Every cover by a fixed number of closed integer intervals, for every
    sufficiently long actual prefix. Its length sums include the endpoints. -/
theorem cover_length (E : ClusterEF.VariableIntervalTheorem) (k p q : ℕ)
    (hq : 0 < q) (slope : (3:ℕ)^p < 2^q) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ l r : Fin k → ℕ,
      (∀ t < M, height t 8 % 2 = 0 → ∃ i, l i ≤ t ∧ t ≤ r i) →
      p*M < q*(∑ i, (r i - l i + 1)) := by
  classical
  have existsBound (j : ℕ) := cover_span_of_EvertseFerretti (ClusterEF.bounded_of_intervals E) j p q hq slope
  choose b hb using existsBound
  let cut := (range (k+1)).sup b
  refine ⟨2*(cut+1),?_⟩
  intro M hM l r cover
  let n := M/2
  have nle : 2*n ≤ M := by dsimp [n]; omega
  have c : ∀ t ∈ times n, ∃ i, l i ≤ t ∧ t ≤ r i := by
    intro t ht
    obtain ⟨lt,even⟩ := mem_times.mp ht
    exact cover t (by omega) even
  obtain ⟨j,hj,P,hs⟩ := assign_intervals l r c
  have bcut : b j ≤ cut := le_sup (f:=b) (mem_range.mpr (by omega))
  have hn : b j ≤ n := by dsimp [n]; omega
  have z := (hb j n hn P).trans_le (Nat.mul_le_mul_left q hs)
  have kpos : 0 < k := by
    obtain ⟨i,_⟩ := cover 0 (by omega) (by decide)
    exact Nat.zero_lt_of_lt i.isLt
  have pq : p < q := by
    by_contra! hx
    have pow : (2:ℕ)^q ≤ 3^p :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) q).trans (Nat.pow_le_pow_right (by decide) hx)
    omega
  have extra : p*(M-2*n) ≤ q*k := by
    have u : M-2*n ≤ 1 := by dsimp [n]; omega
    exact (Nat.mul_le_mul_left p u).trans (by simpa using pq.le.trans (Nat.le_mul_of_pos_right q kpos))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,Nat.mul_add]
  have eq : p*M = p*(2*n)+p*(M-2*n) := by rw [←Nat.mul_add,Nat.add_sub_of_le nle]
  change p*M < q*(∑ i, (r i - l i)) + q*k
  rw [eq]
  exact add_lt_add_of_lt_of_le z extra

/-- Six intervals, each no longer than one tenth of the prefix rounded up,
    eventually fail to contain all even times. -/
theorem no_six_short_intervals (E : ClusterEF.VariableIntervalTheorem) :
    ∃ N : ℕ, ∀ M ≥ N, ∀ l r : Fin 6 → ℕ, (∀ i, r i-l i+1 ≤ (M+9)/10) →
      ¬(∀ t < M, height t 8 % 2 = 0 → ∃ i, l i ≤ t ∧ t ≤ r i) := by
  obtain ⟨N,hn⟩ := cover_length E 6 5 8 (by decide) (by decide)
  refine ⟨max N 240,?_⟩
  intro M hM l r short cov
  have lower := hn M (by omega) l r cov
  have upper : (∑ i, (r i-l i+1)) ≤ 6*((M+9)/10) := by
    calc _ ≤ ∑ _i : Fin 6, (M+9)/10 := sum_le_sum (fun i _ => short i)
         _ = _ := by simp [Nat.mul_comm]
  omega

/-- A single run of odd heights has an elementary all-prefix bound which
    uses no Subspace Theorem. -/
theorem one_odd_run {M s r : ℕ} (within : s+r ≤ M)
    (odd : ∀ j < r, height (s+j) 8 % 2 = 1) : 2^M < 8*3^(M-r) := by
  have eq := odd_block_scale s r odd
  have cop : Nat.Coprime (2^r) (3^r) := ((by decide : Nat.Coprime 2 3).pow_left r).pow_right r
  have hd : 2^r ∣ height s 8-1 := cop.dvd_of_dvd_mul_left ⟨_,eq.symm⟩
  obtain ⟨lo,hi⟩ := height_floor s
  have le := Nat.le_of_dvd (show 0 < height s 8-1 by omega) hd
  have endBound : 2^(s+r) < 8*3^s := by
    rw [pow_add,Nat.mul_comm 8]
    exact (Nat.mul_lt_mul_of_pos_left (show 2^r < height s 8 by omega) (by positivity)).trans_le hi
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le within
  rw [show s+r+d-r=s+d by omega,pow_add 2,pow_add 3,←Nat.mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right endBound (by positivity : 0<2^d)).trans_le
    (Nat.mul_le_mul_left (8*3^s) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d))

#print axioms one_odd_run
#print axioms no_six_short_intervals
#print axioms cover_length

end Antihydra.ClusterIntervals
