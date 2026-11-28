import conjectures.BinaryKaprekar.WeightDynamics

namespace Autoproofs.BinaryKaprekar

theorem weight_eq_zero {x : ℕ} : weight x=0 ↔ x=0 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h₀ : x=0
    · simp [h₀]
    · rw [weight,dif_neg h₀]
      have hhalf := ih (x/2) (by omega)
      omega

theorem complement (w x : ℕ) (hx : x < 2^w) :
    weight (2^w-1-x)+weight x=w := by
  induction w generalizing x with
  | zero =>
    have : x=0 := by simpa using hx
    simp [this]
  | succ w ih =>
    rw [pow_succ] at hx ⊢
    have p : 0 < 2^w := by positivity
    have a := ih (x/2) (by omega)
    have b := bit (x/2) (x%2) (by omega)
    rw [show 2*(x/2)+x%2=x by omega] at b
    rw [show 2^w*2-1-x=2*(2^w-1-x/2)+(1-x%2) by omega,bit _ _ (by omega)]
    omega

private def least (p : ℕ) := 2^p-1
private def second (p : ℕ) := least p+2^(p-1)

private theorem two_lower (x : ℕ) : x=least (weight x) ∨ second (weight x)≤x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h₀ : x=0
    · simp [h₀,least]
    let k := weight (x/2)
    have prev := ih (x/2) (by omega)
    change x/2=least k ∨ second k ≤ x/2 at prev
    have lo : least k ≤ x/2 := by
      rcases prev with h | h
      · exact h.ge
      · exact (Nat.le_add_right (least k) _).trans h
    have wt : weight x=k+x%2 := by rw [weight,dif_neg h₀]
    by_cases hk : k=0
    · have hz := weight_eq_zero.mp hk
      have ex : x=1 := by omega
      left; rw [wt,hk,ex]; decide
    have po : 0 < 2^(k-1) := by positivity
    have pw : 2^k=2^(k-1)*2 := by conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
    rcases (show x%2=0 ∨ x%2=1 by omega) with r | r
    · right; rw [wt,r,Nat.add_zero]
      unfold second least at *
      omega
    · rw [wt,r]
      rcases prev with hp | hp
      · left; unfold least at *; rw [pow_succ]; omega
      · right; unfold second least at *; rw [pow_succ,Nat.add_sub_cancel]; omega

private theorem second_weight {p : ℕ} (hp : 0<p) : weight (second p)=p := by
  have pw : 2^p=2^(p-1)*2 := by conv_lhs => rw [show p=(p-1)+1 by omega,pow_succ]
  have po : 0 < 2^(p-1) := by positivity
  have e : second p=2*2^(p-1)+(2^(p-1)-1) := by unfold second least; omega
  rw [e,split_bits _ _ _ (by omega),weight_ones]
  have w₂ : weight 2=1 := by
    have h₁ : weight 1=1 := by simpa using bit 0 1 (by decide)
    simpa [h₁] using bit 1 0 (by decide)
  omega

private theorem second_lt {p w : ℕ} (hp : 0<p) (hw : p<w) : second p<2^w := by
  have pp : 0<2^p := by positivity
  have pq := Nat.pow_le_pow_right (by decide : 0<2) (show p-1≤p by omega)
  have pr := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤w by omega)
  unfold second least; rw [pow_succ] at pr; omega

/-- All fixed-width rearrangements of a binary word of Hamming weight p. -/
def Rearrangement (w p d : ℕ) := d < 2^w ∧ weight d=p

def SecondSmallest (P : ℕ → Prop) (d : ℕ) :=
  P d ∧ ∃ c, P c ∧ c<d ∧ ∀ v, P v → v=c ∨ d≤v

def SecondLargest (P : ℕ → Prop) (d : ℕ) :=
  P d ∧ ∃ c, P c ∧ d<c ∧ ∀ v, P v → v=c ∨ v≤d

private theorem small_rank {w p : ℕ} (hp : 0<p) (hw : p<w) :
    SecondSmallest (Rearrangement w p) (second p) := by
  have h := second_lt hp hw
  have pp : 0<2^(p-1) := by positivity
  have ls : least p<second p := by unfold second; omega
  refine ⟨⟨h,second_weight hp⟩,least p,⟨by omega,weight_ones p⟩,ls,?_⟩
  intro v hv
  simpa [hv.2] using two_lower v

private theorem large_rank {w p : ℕ} (hp : 0<p) (hw : p<w) :
    SecondLargest (Rearrangement w p) (2^w-1-second (w-p)) := by
  have pwr : 0<2^w := by positivity
  obtain ⟨hs,c,hc,hcs,hh⟩ := small_rank (w := w) (p := w-p) (by omega) (by omega)
  have flip {z : ℕ} (hz : Rearrangement w (w-p) z) :
      Rearrangement w p (2^w-1-z) := by
    obtain ⟨hz,he⟩ := hz
    have h := complement w z hz
    exact ⟨by omega,by omega⟩
  refine ⟨flip hs,2^w-1-c,flip hc,by have := hs.1; omega,?_⟩
  rintro v ⟨hv,hv'⟩
  have hwt := complement w v hv
  rcases hh (2^w-1-v) ⟨by omega,by omega⟩ with he | he
  · left; omega
  · right; omega

/-- The closed-form update is the difference of the two actual order statistics. -/
theorem step_has_ranks (w x : ℕ) (hx : 0<weight x ∧ weight x<w) :
    ∃ lo hi, SecondSmallest (Rearrangement w (weight x)) lo ∧
      SecondLargest (Rearrangement w (weight x)) hi ∧ step w x=hi-lo := by
  let p := weight x
  let q := w-p
  have hp : 0<p := hx.1
  have hq : 0<q := by dsimp [q,p]; omega
  have qp : p+q=w := by dsimp [q,p]; omega
  have hp₂ : 2^p=2^(p-1)*2 := by conv_lhs => rw [show p=(p-1)+1 by omega,pow_succ]
  have hq₂ : 2^q=2^(q-1)*2 := by conv_lhs => rw [show q=(q-1)+1 by omega,pow_succ]
  have ppos : 0<2^(p-1) := by positivity
  have qpos : 0<2^(q-1) := by positivity
  refine ⟨second p,2^w-1-second q,small_rank hp hx.2,large_rank hp hx.2,?_⟩
  change difference p q = _
  unfold difference second least; rw [qp]; omega

private theorem valid {w x : ℕ} (hx : 0<x ∧ x<2^w-1) : 0<weight x ∧ weight x<w := by
  have hh := complement w x (by omega)
  have h₁ := weight_eq_zero (x := x)
  have h₂ := weight_eq_zero (x := 2^w-1-x)
  omega

theorem fixed_width_even (m x : ℕ) (hm : 3≤m) (hx : 0<x ∧ x<2^(2*m)-1) :
    Hits (2*m) x (evenValue m) ∧ step (2*m) (evenValue m)=evenValue m :=
  conjecture8_even m x hm (valid hx)

theorem fixed_width_odd (m x : ℕ) (hm : 3≤m) (hx : 0<x ∧ x<2^(2*m+1)-1) :
    Hits (2*m+1) x (oddHigh m) ∧ step (2*m+1) (oddHigh m)=oddLow m ∧
    step (2*m+1) (oddLow m)=oddHigh m ∧ oddHigh m≠oddLow m :=
  conjecture8_odd m x hm (valid hx)

/-- One subtraction, specified entirely by digit-rearrangement ranks. -/
def RankStep (w x y : ℕ) : Prop :=
  ∃ lo hi, SecondSmallest (Rearrangement w (weight x)) lo ∧
    SecondLargest (Rearrangement w (weight x)) hi ∧ y=hi-lo

private theorem small_unique {P : ℕ → Prop} {u v : ℕ}
    (hu : SecondSmallest P u) (hv : SecondSmallest P v) : u=v := by
  obtain ⟨pu,a,pa,ha,la⟩ := hu
  obtain ⟨pv,b,pb,hb,lb⟩ := hv
  have h₁ := la v pv
  have h₂ := lb u pu
  have h₃ := la b pb
  have h₄ := lb a pa
  omega

private theorem large_unique {P : ℕ → Prop} {u v : ℕ}
    (hu : SecondLargest P u) (hv : SecondLargest P v) : u=v := by
  obtain ⟨pu,a,pa,ha,la⟩ := hu
  obtain ⟨pv,b,pb,hb,lb⟩ := hv
  have h₁ := la v pv
  have h₂ := lb u pu
  have h₃ := la b pb
  have h₄ := lb a pa
  omega

theorem rank_step_iff {w x y : ℕ} (h : 0 < weight x ∧ weight x < w) :
    RankStep w x y ↔ y=step w x := by
  obtain ⟨a,b,ha,hb,he⟩ := step_has_ranks w x h
  constructor
  · rintro ⟨c,d,hc,hd,rfl⟩
    rw [small_unique hc ha,large_unique hd hb,he]
  · rintro rfl
    exact ⟨a,b,ha,hb,he⟩

inductive RankHits (w : ℕ) : ℕ → ℕ → Prop
  | next {x y} : RankStep w x y → RankHits w x y
  | later {x y z} : RankStep w x y → RankHits w y z → RankHits w x z

private theorem to_rank_hits {w x y : ℕ} (h : Hits w x y) (hw : 6≤w)
    (hx : 0<weight x ∧ weight x<w) : RankHits w x y := by
  induction h with
  | next => exact .next ((rank_step_iff hx).mpr rfl)
  | later _ ih => exact .later ((rank_step_iff hx).mpr rfl) (ih (step_mixed hw hx))

private theorem hits_mixed {w x y : ℕ} (h : Hits w x y) (hw : 6≤w)
    (hx : 0<weight x ∧ weight x<w) : 0<weight y ∧ weight y<w := by
  induction h with
  | next => exact step_mixed hw hx
  | later _ ih => exact ih (step_mixed hw hx)

/-- Conjecture 8(i), directly for the subtraction of ranked permutations. -/
theorem permutation_even (m x : ℕ) (hm : 3≤m) (hx : 0<x ∧ x<2^(2*m)-1) :
    RankHits (2*m) x (evenValue m) ∧ RankStep (2*m) (evenValue m) (evenValue m) := by
  obtain ⟨h,he⟩ := fixed_width_even m x hm hx
  have hv := hits_mixed h (by omega) (valid hx)
  exact ⟨to_rank_hits h (by omega) (valid hx),(rank_step_iff hv).mpr he.symm⟩

/-- Conjecture 8(ii), with both directed steps and the exact period. -/
theorem permutation_odd (m x : ℕ) (hm : 3≤m) (hx : 0<x ∧ x<2^(2*m+1)-1) :
    RankHits (2*m+1) x (oddHigh m) ∧ RankStep (2*m+1) (oddHigh m) (oddLow m) ∧
    RankStep (2*m+1) (oddLow m) (oddHigh m) ∧ oddHigh m≠oddLow m := by
  obtain ⟨h,h₁,h₂,hn⟩ := fixed_width_odd m x hm hx
  have hv := hits_mixed h (by omega) (valid hx)
  have hlow := step_mixed (by omega : 6≤2*m+1) hv
  rw [h₁] at hlow
  exact ⟨to_rank_hits h (by omega) (valid hx),(rank_step_iff hv).mpr h₁.symm,
    (rank_step_iff hlow).mpr h₂.symm,hn⟩

end Autoproofs.BinaryKaprekar
