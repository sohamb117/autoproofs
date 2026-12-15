import proofs.Antihydra.RealFiberPrecision
import proofs.Antihydra.MahlerMatching
import proofs.Antihydra.MahlerLagCounts

namespace Antihydra.MahlerMarginalPredictor

open Finset MahlerOrbit MahlerMatching
open private power_cap from proofs.Antihydra.RealFiberPrecision
open private height_strict from proofs.Antihydra.MahlerLagCounts
open private scale from proofs.Antihydra.MahlerMatching

/-- A table guesses the full residue mod 2m from its low residue mod m. -/
def correct (m : ℕ) (g : ℕ→ℕ) (i : ℕ) : Prop :=
  height i 8%(2*m)=g (height i 8%m)

instance (m : ℕ) (g : ℕ→ℕ) (i : ℕ) : Decidable (correct m g i) :=
  inferInstanceAs (Decidable (_=_))

private theorem next_low (x m : ℕ) :
    (3*x/2)%m=(3*(x%(2*m))/2)%m := by
  have e : 3*x = 3*(x%(2*m))+2*(m*(3*(x/(2*m)))) := by
    have h := congrArg (fun z : ℕ => 3*z) (Nat.mod_add_div x (2*m))
    dsimp only at h
    nlinarith only [h]
  rw [e,Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.add_mul_mod_self_left]

private theorem paired {m : ℕ} {g : ℕ→ℕ} {a b : ℕ}
    (e : height a 8%m=height b 8%m) (ca : correct m g a) (cb : correct m g b) :
    p a=p b ∧ height (a+1) 8%m=height (b+1) 8%m := by
  have full : height a 8%(2*m)=height b 8%(2*m) := ca.trans ((congrArg g e).trans cb.symm)
  have even : 2∣2*m := dvd_mul_right _ _
  refine ⟨?_,?_⟩
  · have q := congrArg (fun z : ℕ => z%2) full
    simpa [Nat.mod_mod_of_dvd _ even,p] using q
  · change (3*height a 8/2)%m=(3*height b 8/2)%m
    rw [next_low (height a 8) m,next_low (height b 8) m,full]

private theorem collision (m s : ℕ) (hm : 0<m) :
    ∃ i j, i<j ∧ j≤m ∧ height (s+i) 8%m=height (s+j) 8%m := by
  let f (i : Fin (m+1)) : Fin m := ⟨height (s+i.val) 8%m,Nat.mod_lt _ hm⟩
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h : height (s+a.val) 8%m=height (s+b.val) 8%m := congrArg Fin.val eq
  have nd : a.val≠b.val := fun z => ne (Fin.ext z)
  rcases lt_or_gt_of_ne nd with lt|gt
  · exact ⟨a,b,lt,by have := b.isLt; omega,h⟩
  · exact ⟨b,a,gt,by have := a.isLt; omega,h.symm⟩

/-- One uninterrupted correctly predicted run in the actual seed is
    bounded in terms of its start and the number of table entries. -/
theorem uninterrupted {m s L : ℕ} (hm : 0<m) (g : ℕ→ℕ)
    (ok : ∀ j<L, correct m g (s+j)) : 200*L≤117*s+317*m+600 := by
  by_cases long : m≤L
  swap
  · omega
  obtain ⟨i,j,ij,jm,first⟩ := collision m s hm
  have states (u : ℕ) (ur : u≤L-m) :
      height (s+i+u) 8%m=height (s+j+u) 8%m := by
    induction u with
    | zero => simpa using first
    | succ u ih =>
      exact (paired (ih (by omega)) (by simpa only [Nat.add_assoc] using ok (i+u) (by omega))
        (by simpa only [Nat.add_assoc] using ok (j+u) (by omega))).2
  have matchBits : Match (s+i) (s+j) (L-m) := by
    intro t ht
    exact (paired (states t (by omega)) (by simpa only [Nat.add_assoc] using ok (i+t) (by omega))
      (by simpa only [Nat.add_assoc] using ok (j+t) (by omega))).1
  have sc := scale (by omega : s+i≤s+j) (L-m) matchBits
  have cop : Nat.Coprime (2^(L-m)) (3^(L-m)) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have dvd : 2^(L-m)∣gap (s+i) (s+j) := cop.dvd_of_dvd_mul_left ⟨_,sc.symm⟩
  have pos : 0<gap (s+i) (s+j) := Nat.sub_pos_of_lt (height_strict (by omega : s+i<s+j))
  have bound : 2^(L-m)≤height (s+j) 8 := (Nat.le_of_dvd pos dvd).trans (Nat.sub_le ..)
  have := power_cap bound
  omega

/-- Every large enough dyadic window has an error for every predictor,
    including one selected after seeing that very same window. -/
theorem dyadic_error {m s : ℕ} (hm : 0<m) (large : 317*m+600<83*s) (g : ℕ→ℕ) :
    ∃ j<s, ¬correct m g (s+j) := by
  by_contra! all
  have := uninterrupted hm g all
  omega

def errors (m : ℕ) (g : ℕ→ℕ) (s L : ℕ) :=
  ((range L).filter fun i => ¬correct m g (s+i)).card

private theorem errors_split (m : ℕ) (g : ℕ→ℕ) (s a b : ℕ) :
    errors m g s (a+b)=errors m g s a+errors m g (s+a) b := by
  simp only [errors,Finset.card_filter]
  rw [sum_range_add]
  simp only [Nat.add_assoc]

theorem dyadic_count {m s : ℕ} (hm : 0<m) (large : 317*m+600<83*s)
    (g : ℕ→ℕ) (K : ℕ) : K≤errors m g s (s*2^K-s) := by
  induction K with
  | zero => omega
  | succ K ih =>
    have hpos : 0<2^K := by positivity
    have ss : s≤s*2^K := Nat.le_mul_of_pos_right _ hpos
    have big : 317*m+600<83*(s*2^K) := lt_of_lt_of_le large (Nat.mul_le_mul_left 83 ss)
    obtain ⟨j,hj,miss⟩ := dyadic_error hm big g
    have nonempty : ((range (s*2^K)).filter fun t => ¬correct m g (s*2^K+t)).Nonempty :=
      ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,miss⟩⟩
    have one : 0<errors m g (s*2^K) (s*2^K) := card_pos.mpr nonempty
    rw [pow_succ,←Nat.mul_assoc,show s*2^K*2-s=(s*2^K-s)+s*2^K by omega,
      errors_split,show s+(s*2^K-s)=s*2^K by omega]
    omega

/-- The count applies at any endpoint of a larger observation interval. -/
theorem interval_count {m T L s K : ℕ} (hm : 0<m) (start : T≤s)
    (large : 317*m+600<83*s) (endOK : s*2^K≤T+L) (g : ℕ→ℕ) :
    K≤errors m g T L := by
  have span : s≤s*2^K := Nat.le_mul_of_pos_right _ (by positivity)
  have a := dyadic_count hm large g K
  rw [show L=(s-T)+((s*2^K-s)+(T+L-s*2^K)) by omega,errors_split,
    show T+(s-T)=s by omega,errors_split]
  omega

/-- An optimal table simultaneously chooses the majority in every observed low residue. -/
theorem majority_errors {m : ℕ} (hm : 0<m) (T L : ℕ) :
    let v := fun r => ((range L).filter fun i => height (T+i) 8%(2*m)=r).card
    ∃ g, (∑ r ∈ range m, max (v r) (v (r+m))) + errors m g T L = L := by
  let v := fun r => ((range L).filter fun i => height (T+i) 8%(2*m)=r).card
  let g (r : ℕ) := if v (r+m)≤v r then r else r+m
  let good := (range L).filter fun i => correct m g (T+i)
  have residue (r : ℕ) (hr : r<m) : g r%m=r := by
    dsimp [g]
    split <;> simp [Nat.mod_eq_of_lt hr]
  have maps (i : ℕ) (_ : i ∈ good) : height (T+i) 8%m∈range m :=
    mem_range.mpr (Nat.mod_lt _ hm)
  have total := card_eq_sum_card_fiberwise maps
  have masses (r : ℕ) (hr : r∈range m) :
      (good.filter fun i => height (T+i) 8%m=r).card = max (v r) (v (r+m)) := by
    have hr' := mem_range.mp hr
    have seteq : (good.filter fun i => height (T+i) 8%m=r) =
        (range L).filter fun i => height (T+i) 8%(2*m)=g r := by
      ext i
      simp only [good,mem_filter,correct]
      constructor
      · rintro ⟨⟨a,b⟩,c⟩
        exact ⟨a,c ▸ b⟩
      · rintro ⟨a,b⟩
        have u := congrArg (fun z : ℕ => z%m) b
        have dvd : m∣2*m := dvd_mul_left _ _
        simp only [Nat.mod_mod_of_dvd _ dvd,residue r hr'] at u
        exact ⟨⟨a,u ▸ b⟩,u⟩
    rw [seteq]
    change v (g r)=max (v r) (v (r+m))
    dsimp [g]
    split <;> omega
  have gt : good.card=∑r ∈ range m, max (v r) (v (r+m)) :=
    total.trans (sum_congr rfl masses)
  have h := filter_card_add_filter_neg_card_eq_card (s:=range L) (fun i => correct m g (T+i))
  refine ⟨g,?_⟩
  change (∑r ∈ range m, max (v r) (v (r+m)))+errors m g T L=L
  rw [←gt]
  simpa only [good,errors,card_range] using h

#print axioms majority_errors
#print axioms interval_count
#print axioms uninterrupted
#print axioms dyadic_error
#print axioms dyadic_count

end Antihydra.MahlerMarginalPredictor
