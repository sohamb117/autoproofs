import proofs.LogRank.DenseRankWindows

/-! Group a sequence of successful restrictions by the previous rank of
the prime selected at each step. At the final parent in a group, all
previously selected primes remain deficient on the same matrix. -/

namespace LogRank.DensePrimeHistory

open DenseRankWindows

variable {I : Type*} [DecidableEq I]

private theorem deficient (q R m s : ℕ) (hq : 0<q) (ms : m≤s)
    (cold : q*m ≤ (q-1)*R) (hot : (2*q-1)*R < (2*q)*s) :
    s ≤ 2*q*(s-m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have add : 2*(k+1)*(s-m)+2*(k+1)*m=2*(k+1)*s := by
    rw [← Nat.mul_add,Nat.sub_add_cancel ms]
  have odd : 2*(k+1)-1 = 2*k+1 := by omega
  rw [odd] at hot
  change (k+1)*m≤k*R at cold
  by_cases le : s≤R
  · nlinarith
  · have le' := Nat.mul_le_mul_left k (Nat.le_of_not_ge le)
    nlinarith

private theorem bucket {n q B : ℕ} (hq : 0<q)
    (m : ℕ → I → ℕ) (s : ℕ → ℕ) (choose : Fin n → I)
    (under : ∀ (j:Fin n) p, m j p≤s j)
    (mono : ∀ {a b : ℕ}, a≤b → ∀ p,m b p≤m a p)
    (hit : ∀ j:Fin n, q*m (j.val+1) (choose j) ≤ (q-1)*m j (choose j))
    (pack : ∀ (j : Fin n), 0<s j → ∀ E:Finset I, (∀ p∈E, s j≤2*q*(s j-m j p)) → E.card≤B)
    (R : ℕ) (S : Finset (Fin n)) (range : ∀ j∈S,
      (2*q-1)*R < (2*q)*m j (choose j) ∧ m j (choose j) ≤ R) : S.card ≤ B+1 := by
  classical
  by_cases empty : S.Nonempty
  · let last := S.max' empty
    have last_mem : last∈S := S.max'_mem empty
    have after {u v : Fin n} (uS : u∈S) (lt : u<v) :
        q*m v (choose u) ≤ (q-1)*R :=
      (Nat.mul_le_mul_left q (mono (by exact Nat.succ_le_of_lt lt : u.val+1≤v.val) _)).trans
        ((hit u).trans (Nat.mul_le_mul_left _ (range u uS).2))
    have different {u v : Fin n} (uS : u∈S) (vS : v∈S) (lt : u<v) : choose u ≠ choose v := by
      intro same
      have cold := after uS lt
      rw [same] at cold
      have high := (range v vS).1
      have scales : 2*(q-1)≤2*q-1 := by omega
      have clash := (Nat.mul_le_mul_left 2 cold).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right R scales)
      rw [Nat.mul_assoc] at high
      exact (Nat.not_lt_of_ge clash) high
    let earlier := S.erase last
    have incl : earlier ⊆ S := Finset.erase_subset _ _
    have inject : Set.InjOn choose (earlier : Set (Fin n)) := by
      intro u hu v hv eqn
      rcases lt_trichotomy u v with lt|rfl|gt
      · exact ((different (incl hu) (incl hv) lt) eqn).elim
      · rfl
      · exact ((different (incl hv) (incl hu) gt) eqn.symm).elim
    have hot := ((range last last_mem).1).trans_le (Nat.mul_le_mul_left (2*q) (under last (choose last)))
    have pos : 0<s last := by
      apply Nat.pos_of_ne_zero
      intro z
      rw [z,Nat.mul_zero] at hot
      exact Nat.not_lt_zero _ hot
    have cap := pack last pos (earlier.image choose) (by
      intro p hp
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      have lt : u<last := lt_of_le_of_ne (S.le_max' u (incl hu)) (Finset.mem_erase.mp hu).1
      exact deficient q R (m last (choose u)) (s last) hq (under last _) (after (incl hu) lt) hot)
    rw [Finset.card_image_of_injOn inject] at cap
    dsimp only [earlier] at cap
    have eqn := Finset.card_erase_add_one last_mem
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

/-- The number of successful nested prime-rank hits is at most a single
packing bound per scale of the selected rank. The ambient rank can exceed
the upper endpoint of that scale. -/
theorem length_le (n d q B : ℕ) (hq : 0<q) (m : ℕ → I → ℕ) (s : ℕ → ℕ) (choose : Fin n → I)
    (top : ∀ j:Fin n, s j≤2^d) (under : ∀ (j:Fin n) p, m j p≤s j)
    (mono : ∀ {a b : ℕ}, a≤b → ∀ p,m b p≤m a p)
    (positive : ∀ j:Fin n, 0<m j (choose j))
    (hit : ∀ j:Fin n, q*m (j.val+1) (choose j) ≤ (q-1)*m j (choose j))
    (pack : ∀ (j : Fin n),0<s j → ∀ E:Finset I,(∀ p∈E, s j≤2*q*(s j-m j p)) → E.card≤B) :
    n ≤ (2*q*(d+1))*(B+1) := by
  classical
  let t := 2*q*(d+1)
  let z := cap (2*q) d
  have tpos : 0<t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have end_cap : z t=0 := cap_zero (2*q) d (by omega)
  have last (j : Fin n) : z ((t-1)+1) < m j (choose j) := by
    rw [Nat.sub_add_cancel tpos,end_cap]
    exact positive j
  have crosses (j : Fin n) : ∃ b, z (b+1) < m j (choose j) := ⟨_,last j⟩
  let slot (j : Fin n) := Nat.find (crosses j)
  have slot_lt (j : Fin n) : slot j<t := by
    have le := Nat.find_min' (crosses j) (last j)
    dsimp only [slot]
    omega
  have fits (j : Fin n) : m j (choose j)≤z (slot j) := by
    cases e : slot j with
    | zero => exact (under j _).trans (top j)
    | succ b =>
      apply Nat.le_of_not_gt
      intro no
      have earlier := Nat.find_min' (crosses j) no
      change slot j≤b at earlier
      omega
  have total := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.range t) (f:=slot)
    (fun j _ ↦ Finset.mem_range.mpr (slot_lt j))
  have limit (b : ℕ) : (Finset.univ.filter (fun j : Fin n ↦ slot j=b)).card ≤ B+1 := by
    apply bucket hq m s choose under mono hit pack (z b)
    intro j hj
    have e := (Finset.mem_filter.mp hj).2
    have hi := fits j
    have lo := Nat.find_spec (crosses j)
    change z (slot j+1) < m j (choose j) at lo
    rw [e] at hi lo
    rw [show z (b+1)=((2*q-1)*z b)/(2*q) from cap_next ..] at lo
    exact ⟨(Nat.div_lt_iff_lt_mul (by omega : 0<2*q)).mp lo |>.trans_le (Nat.le_of_eq (Nat.mul_comm ..)),hi⟩
  calc
    n = ∑ b ∈ Finset.range t, (Finset.univ.filter (fun j : Fin n ↦ slot j=b)).card := by simpa using total
    _ ≤ ∑ _b ∈ Finset.range t, (B+1) := Finset.sum_le_sum (fun b _ ↦ limit b)
    _ = (2*q*(d+1))*(B+1) := by simp [t]

end LogRank.DensePrimeHistory
