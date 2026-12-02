import proofs.Antihydra.TrueCofactorCensus
import proofs.Antihydra.TrueCofactorCluster
import Mathlib.Order.Interval.Finset.Nat

namespace Antihydra.TrueCofactorInventory

open Finset TrueCofactor TrueCofactorCensus TrueCofactorCluster MahlerQuarter

/-- The next even-height round seen from the start of a post-hit run. -/
def nextHit (s : ℕ) : ℕ := s+padicValNat 2 (y s)

private theorem time_bounds {T m s : ℕ} (mem : s∈starts T m) : T+1≤s ∧ s≤T+m := by
  obtain ⟨i,hi,_,eq⟩ := mem_starts.mp mem
  omega

private theorem increasing {T m s t : ℕ} (ht : t∈starts T m)
    (st : s<t) : nextHit s<nextHit t := by
  have first := first_before st (starts_hit ht st) (decompose s)
  change s+padicValNat 2 (y s)<t+padicValNat 2 (y t)
  omega

private theorem repeated_interval {T m s : ℕ} (hs : s∈nonLast T m) :
    ∃ d b : ℕ, T+1≤s ∧ s+d≤T+m ∧ evens s<evens (s+d) ∧ y (s+d)=2^b*label s := by
  obtain ⟨hs,t,ht,st,eq⟩ := mem_filter.mp hs
  have d : s+(t-s)=t := by omega
  refine ⟨t-s,padicValNat 2 (y t),(time_bounds hs).1,?_,?_,?_⟩ <;> rw [d]
  · exact (time_bounds ht).2
  · exact starts_hit ht st
  · rw [eq]
    exact decompose t

private theorem count_spread {T m w : ℕ}
    (width : ∀ s∈nonLast T m, ∀ t∈nonLast T m, nextHit s≤nextHit t → nextHit t<nextHit s+w) :
    (nonLast T m).card≤w := by
  classical
  by_cases ne : (nonLast T m).Nonempty
  · obtain ⟨s,hs,least⟩ := exists_min_image (nonLast T m) nextHit ne
    have bound : (nonLast T m).card≤(Ico (nextHit s) (nextHit s+w)).card := by
      apply card_le_card_of_injOn nextHit
      · intro t ht
        exact mem_Ico.mpr ⟨least t ht,width s hs t ht (least t ht)⟩
      · intro t ht u hu eq
        have ht' : t∈starts T m := (mem_filter.mp ht).1
        have hu' : u∈starts T m := (mem_filter.mp hu).1
        rcases lt_trichotomy t u with less|same|greater
        · exact ((increasing hu' less).ne eq).elim
        · exact same
        · exact ((increasing ht' greater).ne eq.symm).elim
    simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using bound
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp

/-- The recurring starts inject, via their next genuine even heights, into
one short interval of integer times. -/
theorem exceptions {j T m : ℕ} (late : 2*j≤T+1) (ending : T+m≤2^j) :
    (nonLast T m).card≤2*j+5 := by
  apply count_spread
  intro s hs t ht order
  obtain ⟨d,b,sl,send,sh,sfact⟩ := repeated_interval hs
  obtain ⟨f,e,tl,tend,th,tfact⟩ := repeated_interval ht
  exact sharp_close (j:=j) (by omega) (by omega) (send.trans ending) (tend.trans ending) sh th
    (label_odd s) (label_odd t) (decompose s) sfact (decompose t) tfact order

/-- At most eight non-last occurrences lie in a terminal half, even as
the full prefix grows without bound. -/
theorem half_exceptions {T m : ℕ} (half : T+m≤2*(T+1)) : (nonLast T m).card≤8 := by
  apply count_spread
  intro s hs t ht order
  obtain ⟨d,b,sl,send,sh,sfact⟩ := repeated_interval hs
  obtain ⟨f,e,tl,tend,th,tfact⟩ := repeated_interval ht
  exact half_close (N:=T+m) (by omega) (by omega) send tend sh th
    (label_odd s) (label_odd t) (decompose s) sfact (decompose t) tfact order

theorem half_inventory {T m : ℕ} (half : T+m≤2*(T+1)) :
    evens (T+m)≤evens T+(labels T m).card+8 := by
  have ex := half_exceptions half
  have bal := nonLast_balance T m
  omega

private theorem cover {T m : ℕ} : labels T m ⊆ labels 0 (T+m) := by
  intro q h
  obtain ⟨s,hs,eq⟩ := mem_image.mp h
  apply mem_image.mpr
  refine ⟨s,?_,eq⟩
  obtain ⟨i,hi,hit,time⟩ := mem_starts.mp hs
  exact mem_starts.mpr ⟨T+i,by omega,by simpa using hit,by simpa using time⟩

private theorem count_le_time (N : ℕ) : evens N≤N := by
  induction N with
  | zero => decide
  | succ k ih =>
    rw [evens_step]
    rcases bit_cases k with h|h <;> omega

/-- At all times the number of distinct genuine post-hit odd parts
differs from the actual number of even heights by at most logarithmically many. -/
theorem inventory {N j : ℕ} (ending : N≤2^j) :
    evens N≤(labels 0 N).card+4*j+5 := by
  by_cases early : N<2*j
  · have e := count_le_time N
    omega
  have eq : 2*j+(N-2*j)=N := by omega
  have ex := exceptions (j:=j) (T:=2*j) (m:=N-2*j) (by omega) (by omega)
  have bal := nonLast_balance (2*j) (N-2*j)
  have sub := card_le_card (cover (T:=2*j) (m:=N-2*j))
  rw [eq] at bal sub
  have init := count_le_time (2*j)
  omega

/-- A hypothetical first negative prefix can have at most logarithmically
many repetitions among its N/3 post-hit odd parts. -/
theorem critical_inventory {N j : ℕ} (ending : N≤2^j) (bank : credit N 8= -1) :
    N≤3*(labels 0 N).card+12*j+16 := by
  have inv := inventory ending
  rw [credit_eq_evens] at bank
  omega

#print axioms exceptions
#print axioms half_inventory
#print axioms inventory
#print axioms critical_inventory

end Antihydra.TrueCofactorInventory
