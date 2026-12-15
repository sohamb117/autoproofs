import proofs.Antihydra.AcceleratedSuffix
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace Antihydra.AcceleratedForest

open Finset

/-- The positions of the even heights before a first failure, numbered from zero. -/
structure Packed (D L r : ℕ) where
  times : Fin r → Fin L
  increasing : StrictMono times
  deadline : ∀ i, (times i).val ≤ D + 3*i.val

/-- Strict ordering places the i-th event no earlier than offset i. -/
theorem Packed.earliest {D L r : ℕ} (P : Packed D L r) (i : Fin r) :
    i.val ≤ (P.times i).val := by
  have at_index (j : ℕ) (hj : j<r) : j ≤ (P.times ⟨j,hj⟩).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      have prev := ih (by omega)
      have step : (P.times ⟨j,by omega⟩).val < (P.times ⟨j+1,hj⟩).val :=
        P.increasing (show (⟨j,by omega⟩ : Fin r) < ⟨j+1,hj⟩ from Nat.lt_succ_self _)
      omega
  exact at_index i i.isLt

/-- Numerator contributed by the occupied positions in the window. -/
def payload {D L r : ℕ} (P : Packed D L r) : ℕ :=
  ∑ i, 2^(P.times i).val * 3^(L-1-(P.times i).val)

/-- The endpoint equation is impossible for every permitted arrangement
of these r even heights. -/
def Excluded (D y r : ℕ) : Prop :=
  ∀ (P : Packed D (D+3*r+1) r) (z : ℕ),
    2^(D+3*r+1)*z ≠ 3^(D+3*r+1)*y + payload P

private def events (s L : ℕ) := (range L).filter (fun i => height (s+i) 8 % 2 = 0)

private lemma count (s L : ℕ) : evens (s+L) = evens s + (events s L).card :=
  OrbitWindow.evens_window_card s L

private lemma event_mem {s L j : ℕ} :
    j ∈ events s L ↔ j<L ∧ height (s+j) 8%2=0 := by
  simp [events]

private lemma earlier_count (s L : ℕ) (i : Fin (events s L).card) :
    (events s ((events s L).orderEmbOfFin rfl i)).card = i.val := by
  let S := events s L
  let e := S.orderEmbOfFin rfl
  have hm (j : Fin S.card) := S.orderEmbOfFin_mem rfl j
  have he : (Iio i).map e.toEmbedding = events s (e i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact event_mem.mpr ⟨e.strictMono (mem_Iio.mp hj),(event_mem.mp (hm j)).2⟩
    · intro hx
      obtain ⟨lt,even⟩ := event_mem.mp hx
      have hxS : x ∈ S := event_mem.mpr ⟨lt.trans (event_mem.mp (hm i)).1,even⟩
      have in_image : x ∈ univ.map e.toEmbedding := by
        simpa only [e,S.map_orderEmbOfFin_univ rfl] using hxS
      obtain ⟨j,_,rfl⟩ := mem_map.mp in_image
      exact mem_map.mpr ⟨j,mem_Iio.mpr (e.lt_iff_lt.mp lt),rfl⟩
  change (events s (e i)).card = i.val
  rw [←he,card_map,Fin.card_Iio]

private lemma weight_eq (s L : ℕ) :
    AcceleratedSuffix.recent s L = ∑ i : Fin (events s L).card,
      2^((events s L).orderEmbOfFin rfl i)*3^(L-1-((events s L).orderEmbOfFin rfl i)) := by
  let S := events s L
  let w (j : ℕ) := 2^j * 3^(L-1-j)
  calc
    AcceleratedSuffix.recent s L = ∑ j ∈ S, w j := by
      unfold AcceleratedSuffix.recent S events
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : height (s+j) 8 % 2 = 0 <;> simp [h,OrbitWindow.digit,w]
    _ = _ := by
      conv_lhs => rw [←S.map_orderEmbOfFin_univ rfl]
      rw [sum_map]
      rfl

/-- Immediately before the first negative prefix, the j-th even must
already have occurred by ordinary offset D+3j. -/
theorem first_failure {s L D : ℕ} (anchor : credit s 8 = (D:ℤ))
    (prior : ∀ j<L, 0 ≤ credit (s+j) 8) (endCredit : credit (s+L) 8 = -1) :
    ∃ (r : ℕ) (P : Packed D L r), L=D+3*r+1 ∧
      2^L*(height (s+L) 8-1) = 3^L*(height s 8-1)+payload P := by
  let S := events s L
  let e := S.orderEmbOfFin rfl
  have hm (i : Fin S.card) := event_mem.mp (S.orderEmbOfFin_mem rfl i)
  let pos (i : Fin S.card) : Fin L := ⟨e i,(hm i).1⟩
  have deadline (i : Fin S.card) : (pos i).val ≤ D+3*i.val := by
    have safe := prior (e i) (hm i).1
    have cnt := count s (e i)
    rw [earlier_count] at cnt
    rw [credit_eq_evens] at anchor safe
    dsimp only [pos]
    omega
  let P : Packed D L S.card := ⟨pos,(fun _ _ h => e.strictMono h),deadline⟩
  refine ⟨S.card,P,?_,?_⟩
  · have cnt := count s L
    change evens (s+L) = evens s + S.card at cnt
    rw [credit_eq_evens] at anchor endCredit
    omega
  · simpa only [weight_eq,payload,P,pos,e,S] using AcceleratedSuffix.recent_affine s L

private theorem first_drop {s L : ℕ} (prior : ∀ j<L, 0 ≤ credit (s+j) 8)
    (bad : credit (s+L) 8 < 0) (at_start : 0 ≤ credit s 8) :
    credit (s+L) 8 = -1 := by
  cases L with
  | zero => simp at bad; omega
  | succ j =>
    have prev := prior j (Nat.lt_succ_self _)
    rw [←Nat.add_assoc,credit] at bad ⊢
    split <;> split at bad <;> omega

private lemma excludes_length {D y r L z : ℕ} (h : Excluded D y r)
    (len : L=D+3*r+1) (P : Packed D L r) (eq : 2^L*z = 3^L*y + payload P) : False := by
  subst L
  exact h P z eq

/-- Excluding all first-failure sizes through a horizon proves survival
and an explicit lower bound on the number of even heights gained. -/
theorem skip {s D y h : ℕ} (anchor : credit s 8 = (D:ℤ))
    (heightAt : height s 8-1=y) (past : ¬haltedBy s 8)
    (exclude : ∀ r, D+3*r+1 ≤ h → Excluded D y r) :
    ¬haltedBy (s+h) 8 ∧ h ≤ D+3*(evens (s+h)-evens s) := by
  classical
  have safe : ¬haltedBy (s+h) 8 := by
    rintro ⟨t,ht,negative⟩
    have after : s<t := by
      by_contra! before
      exact past ⟨t,before,negative⟩
    have ex : ∃ j, credit (s+j) 8 < 0 := ⟨t-s,by simpa [Nat.add_sub_of_le after.le] using negative⟩
    let L := Nat.find ex
    have bad : credit (s+L) 8 < 0 := Nat.find_spec ex
    have prior (j) (hj : j<L) : 0 ≤ credit (s+j) 8 :=
      le_of_not_gt (Nat.find_min ex hj)
    have bound : L ≤ t-s := Nat.find_min' ex (by simpa [Nat.add_sub_of_le after.le] using negative)
    obtain ⟨r,P,len,eq⟩ := first_failure anchor prior (first_drop prior bad (by omega))
    rw [heightAt] at eq
    exact excludes_length (exclude r (by omega)) len P eq
  refine ⟨safe,?_⟩
  have now : 0 ≤ credit (s+h) 8 := le_of_not_gt (fun neg => safe ⟨s+h,le_rfl,neg⟩)
  have cnt := count s h
  rw [credit_eq_evens] at now anchor
  omega

/-- The anchor and its four past rounds can be checked directly. The
next seventeen rounds follow solely from the four excluded forest sizes. -/
theorem seed_block (h : ∀ r, r ≤ 3 → Excluded 5 39 r) :
    ¬haltedBy 21 8 ∧ evens 4 + 4 ≤ evens 21 := by
  have past : ¬haltedBy 4 8 := by
    rintro ⟨t,ht,neg⟩
    have possible : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
    rcases possible with rfl|rfl|rfl|rfl|rfl <;> norm_num [credit,height] at neg
  have ans := skip (s:=4) (h:=17) (D:=5) (y:=39) (by decide) (by decide) past
    (fun r hr => h r (by omega))
  have budget : 17 ≤ 5+3*(evens 21-evens 4) := ans.2
  exact ⟨ans.1,by omega⟩

#print axioms first_failure
#print axioms skip
#print axioms seed_block

end Antihydra.AcceleratedForest
