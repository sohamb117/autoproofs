import proofs.Antihydra.TrueCofactorThree
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Antihydra.TrueCofactorCensus

open Finset TrueCofactor MahlerQuarter

/-- Times immediately following an even height at a round in [T,T+m). -/
def starts (T m : ℕ) : Finset ℕ :=
  ((range m).filter fun i => evenBit (T+i)=1).image (fun i => T+i+1)

/-- The odd part of the shifted height h_s−1. -/
def label (s : ℕ) : ℕ := y s / 2^(padicValNat 2 (y s))

def labels (T m : ℕ) : Finset ℕ := (starts T m).image label

theorem decompose (s : ℕ) : y s=2^(padicValNat 2 (y s))*label s :=
  (Nat.mul_div_cancel' pow_padicValNat_dvd).symm

theorem label_odd (s : ℕ) : label s%2=1 := by
  by_contra h
  have div : 2∣label s := by omega
  obtain ⟨k,eq⟩ := div
  apply pow_succ_padicValNat_not_dvd (p:=2) (positive s).ne'
  exact ⟨k, by calc
    y s = _ := decompose s
    _ = _ := by rw [eq,pow_succ]; ring⟩

theorem mem_starts {T m s : ℕ} : s∈starts T m ↔
    ∃ i<m, evenBit (T+i)=1 ∧ T+i+1=s := by
  simp [starts, and_assoc]

theorem starts_card (T m : ℕ) : (starts T m).card+evens T=evens (T+m) := by
  have inj : Function.Injective (fun i : ℕ => T+i+1) := by
    intro i j h
    change T+i+1=T+j+1 at h
    omega
  unfold starts
  rw [card_image_of_injective _ inj]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show T+(m+1)=(T+m)+1 by omega,evens_step,range_succ,filter_insert]
    have fresh : m∉(range m).filter (fun i => evenBit (T+i)=1) := by simp
    rcases bit_cases (T+m) with bit|bit
    · simp [bit,ih]
    · simp [bit,fresh]; omega

theorem starts_hit {T m s t : ℕ} (ht : t∈starts T m) (before : s<t) :
    evens s<evens t := by
  obtain ⟨i,_,hit,rfl⟩ := mem_starts.mp ht
  have mono : Monotone evens := monotone_nat_of_le_succ fun n => by rw [evens_step]; omega
  have h := mono (show s≤T+i by omega)
  rw [evens_step,hit]
  omega

/-- In increasing time order, three post-even heights never all have the same odd part. -/
def NoTriple (T m : ℕ) : Prop :=
  ∀ s∈starts T m, ∀ t∈starts T m, ∀ u∈starts T m,
    s<t → t<u → label s=label t → label t≠label u

def NoPair (T m : ℕ) : Prop :=
  ∀ s∈starts T m, ∀ t∈starts T m, s<t → label s≠label t

private theorem fiber_le_two {T m : ℕ} (apart : NoTriple T m) (q : ℕ) :
    ((starts T m).filter (fun s => label s=q)).card≤2 := by
  let F := (starts T m).filter (fun s => label s=q)
  change F.card≤2
  by_contra! large
  have ne : F.Nonempty := card_pos.mp (by omega)
  let a := F.min' ne
  have ha : a∈F := min'_mem F ne
  have sz := card_erase_of_mem ha
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (show 1<(F.erase a).card by omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  have ab : a<b := lt_of_le_of_ne (min'_le F b hb) ba.symm
  have ac : a<c := lt_of_le_of_ne (min'_le F c hc) ca.symm
  obtain ⟨aS,aq⟩ := mem_filter.mp ha
  obtain ⟨bS,bq⟩ := mem_filter.mp hb
  obtain ⟨cS,cq⟩ := mem_filter.mp hc
  rcases lt_or_gt_of_ne bc with h|h
  · exact apart a aS b bS c cS ab h (aq.trans bq.symm) (bq.trans cq.symm)
  · exact apart a aS c cS b bS ac h (aq.trans cq.symm) (cq.trans bq.symm)

theorem half_count {T m : ℕ} (apart : NoTriple T m) :
    evens (T+m)-evens T≤2*(labels T m).card := by
  have cnt := starts_card T m
  have h : (starts T m).card≤2*(labels T m).card := calc
    _ = ∑ q ∈ labels T m, ((starts T m).filter (fun s => label s=q)).card :=
      card_eq_sum_card_image label (starts T m)
    _ ≤ ∑ _q ∈ labels T m, 2 := sum_le_sum fun q _ => fiber_le_two apart q
    _ = _ := by simp [Nat.mul_comm]
  omega

theorem full_count {T m : ℕ} (apart : NoPair T m) :
    (labels T m).card+evens T=evens (T+m) := by
  have hi : Set.InjOn label (starts T m) := by
    intro s hs t ht eq
    rcases lt_trichotomy s t with st|st|st
    · exact (apart s hs t ht st eq).elim
    · exact st
    · exact (apart t ht s hs st eq.symm).elim
  unfold labels
  rw [card_image_iff.mpr hi]
  exact starts_card T m

theorem critical_half {T m : ℕ} (cross : credit (T+m) 8 = -1) (apart : NoTriple T m) :
    T+m≤6*(labels T m).card+3*evens T+1 := by
  have bound := half_count apart
  rw [credit_eq_evens] at cross
  omega

theorem critical_full {T m : ℕ} (cross : credit (T+m) 8 = -1) (apart : NoPair T m) :
    T+m=3*(labels T m).card+3*evens T+1 := by
  have bound := full_count apart
  rw [credit_eq_evens] at cross
  omega

/-- A post-even start whose odd part appears again inside the same window. -/
noncomputable def nonLast (T m : ℕ) : Finset ℕ := by
  classical
  exact (starts T m).filter (fun s => ∃ t∈starts T m, s<t ∧ label s=label t)

theorem mem_nonLast {T m s : ℕ} : s∈nonLast T m ↔
    s∈starts T m ∧ ∃ t∈starts T m, s<t ∧ label s=label t := by
  classical
  exact mem_filter

/-- Each label has exactly one last occurrence. Every earlier occurrence
contributes one to the difference between the hit count and the label count. -/
theorem nonLast_balance (T m : ℕ) :
    (nonLast T m).card+(labels T m).card+evens T=evens (T+m) := by
  classical
  let L := starts T m \ nonLast T m
  have sub : nonLast T m⊆starts T m := fun _ h => (mem_nonLast.mp h).1
  have Lsub : L⊆starts T m := sdiff_subset
  have img : L.image label=labels T m := by
    apply Subset.antisymm (image_subset_image Lsub)
    intro q hq
    obtain ⟨s,hs,eq⟩ := mem_image.mp hq
    let F := (starts T m).filter (fun t => label t=q)
    have ne : F.Nonempty := ⟨s,mem_filter.mpr ⟨hs,eq⟩⟩
    let last := F.max' ne
    have hm : last∈F := max'_mem F ne
    obtain ⟨hl,hlq⟩ := mem_filter.mp hm
    refine mem_image.mpr ⟨last,mem_sdiff.mpr ⟨hl,?_⟩,hlq⟩
    intro repeated
    obtain ⟨t,ht,lt,weq⟩ := (mem_nonLast.mp repeated).2
    have htF : t∈F := mem_filter.mpr ⟨ht,weq.symm.trans hlq⟩
    exact (not_lt_of_ge (le_max' F t htF)) lt
  have inj : Set.InjOn label L := by
    intro s hs t ht eq
    rcases lt_trichotomy s t with lt|same|lt
    · exact ((mem_sdiff.mp hs).2 (mem_nonLast.mpr ⟨Lsub hs,t,Lsub ht,lt,eq⟩)).elim
    · exact same
    · exact ((mem_sdiff.mp ht).2 (mem_nonLast.mpr ⟨Lsub ht,s,Lsub hs,lt,eq.symm⟩)).elim
  have c : (labels T m).card=L.card := img ▸ card_image_iff.mpr inj
  have split : L.card+(nonLast T m).card=(starts T m).card := card_sdiff_add_card_eq_card sub
  have cnt := starts_card T m
  omega

/-- In every dyadic horizon the actual post-even labels occur at most twice
past the stated logarithmic cutoff. -/
theorem dyadic_no_triple {T m j : ℕ} (late : 10+10*j≤T+1) (ending : T+m≤2^j) :
    NoTriple T m := by
  intro s hs t ht u hu st tu eq₁ eq₂
  obtain ⟨i,_,_,si⟩ := mem_starts.mp hs
  obtain ⟨k,hk,_,uk⟩ := mem_starts.mp hu
  exact TrueCofactorThree.three (j:=j) (s:=s) (t:=t) (u:=u)
    (by omega) (by omega) st tu (starts_hit ht st) (starts_hit hu tu)
    (label_odd s) (decompose s) (by rw [eq₁]; exact decompose t)
    (by rw [eq₁,eq₂]; exact decompose u)

theorem dyadic_half {T m j : ℕ} (late : 10+10*j≤T+1) (ending : T+m≤2^j) :
    evens (T+m)-evens T≤2*(labels T m).card :=
  half_count (dyadic_no_triple late ending)

theorem dyadic_critical_half {T m j : ℕ} (late : 10+10*j≤T+1) (ending : T+m≤2^j)
    (cross : credit (T+m) 8 = -1) : T+m≤6*(labels T m).card+3*evens T+1 :=
  critical_half cross (dyadic_no_triple late ending)

/-- The elementary gap excludes a repeated label throughout any window
whose maximum possible power of three is below its first shifted height. -/
theorem short_no_pair {T m : ℕ} (cap : 3^m≤y (T+1)) : NoPair T m := by
  intro s hs t ht st eq
  obtain ⟨i,hi,_,si⟩ := mem_starts.mp hs
  obtain ⟨k,hk,_,tk⟩ := mem_starts.mp ht
  have step : s+(t-s)=t := by omega
  have mono : Monotone y := monotone_nat_of_le_succ fun n => by
    change height n 8-1≤3*height n 8/2-1
    omega
  have low := cap.trans (mono (show T+1≤s by omega))
  have high := TrueCofactorEqual.elementary_gap (s:=s) (d:=t-s) (b:=padicValNat 2 (y t))
    (by rw [step]; exact starts_hit ht st) (decompose s) (by rw [step,eq]; exact decompose t)
  have bound : (3:ℕ)^(t-s)≤3^m := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem short_full {T m : ℕ} (short : 3*m≤T+1) :
    (labels T m).card+evens T=evens (T+m) := by
  apply full_count
  apply short_no_pair
  have low := lower (T+1)
  have h : (3:ℝ)^m ≤ (3/2:ℝ)^(T+1) := calc
    _ ≤ ((3/2:ℝ)^3)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    _ = (3/2:ℝ)^(3*m) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) short
  have pos : 0≤(3/2:ℝ)^(T+1) := by positivity
  exact_mod_cast show (3:ℝ)^m ≤ (y (T+1):ℝ) by linarith

/-- The published two-logarithm estimate is an explicit premise. -/
theorem dyadic_no_pair (R : TrueCofactorEqual.RhinBound) {T m j : ℕ}
    (late : 11+23*j≤T+1) (ending : T+m≤2^j) : NoPair T m := by
  intro s hs t ht st eq
  obtain ⟨i,hi,_,si⟩ := mem_starts.mp hs
  obtain ⟨k,hk,_,tk⟩ := mem_starts.mp ht
  have step : s+(t-s)=t := by omega
  have hit := starts_hit ht st
  have diff := TrueCofactorEqual.dyadic_distinct R (j:=j) (s:=s) (d:=t-s)
    (b:=padicValNat 2 (y t)) (by omega) (by omega) (by rwa [step]) (decompose s)
  exact diff (by rw [step,eq]; exact decompose t)

theorem dyadic_full (R : TrueCofactorEqual.RhinBound) {T m j : ℕ}
    (late : 11+23*j≤T+1) (ending : T+m≤2^j) :
    (labels T m).card+evens T=evens (T+m) :=
  full_count (dyadic_no_pair R late ending)

theorem dyadic_critical (R : TrueCofactorEqual.RhinBound) {T m j : ℕ}
    (late : 11+23*j≤T+1) (ending : T+m≤2^j) (cross : credit (T+m) 8 = -1) :
    T+m=3*(labels T m).card+3*evens T+1 :=
  critical_full cross (dyadic_no_pair R late ending)

#print axioms half_count
#print axioms full_count
#print axioms critical_half
#print axioms critical_full
#print axioms nonLast_balance
#print axioms dyadic_half
#print axioms dyadic_critical_half
#print axioms short_full
#print axioms dyadic_no_pair
#print axioms dyadic_critical

end Antihydra.TrueCofactorCensus
