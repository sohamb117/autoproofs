import proofs.Antihydra.QuantitativeWindows
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Antihydra.QuantitativeCover

open QuantitativeWindows

/-- If the height of dyadic start 2^j has logarithm in [2^j/3, 3*2^j],
    a single logarithmic interval [a, w*a] has fewer than b index gaps once
    9*w < 2^b. Its location can be arbitrary. -/
theorem height_interval_card (s : Finset ℕ) (g : ℕ → ℝ) {a w : ℝ} {b : ℕ}
    (hw : 0 ≤ w) (width : 9*w < (2:ℝ)^b)
    (h : ∀ j ∈ s, (2:ℝ)^j ≤ 3*g j ∧ g j ≤ 3*(2:ℝ)^j ∧ a ≤ g j ∧ g j ≤ w*a) :
    s.card ≤ b := by
  classical
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    obtain ⟨_,hi,ai,_⟩ := h i (s.min'_mem hs)
    have subset : s ⊆ Finset.Ico i (i+b) := by
      intro j hj
      obtain ⟨left,_,_,right⟩ := h j hj
      have upper : (2:ℝ)^j ≤ (9*w)*(2:ℝ)^i := by
        have hmul := mul_le_mul_of_nonneg_left (ai.trans hi) hw
        linarith
      have upper' : (2:ℝ)^j < 2^(i+b) := by
        rw [pow_add, mul_comm]
        exact upper.trans_lt (mul_lt_mul_of_pos_right width (by positivity))
      exact Finset.mem_Ico.mpr ⟨s.min'_le j hj, (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp upper'⟩
    simpa using Finset.card_le_card subset
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Parameters of Evertse--Ferretti, Corollary 1.3, at ε = 1/32.
    These functions use the logarithm of the projective height. -/
noncomputable def efIntervals (d : ℕ) : ℝ :=
  1000000 * (2:ℝ)^(2*d) * (d:ℝ)^12 * 1024 * Real.log (192*(d:ℝ))

noncomputable def efWidth (d : ℕ) : ℝ := 64*(d:ℝ)*Real.log (6*(d:ℝ))

noncomputable def efInitial (d : ℕ) : ℝ := 32*(d:ℝ)*Real.log (d:ℝ)

private theorem dim_pow (d : ℕ) : (d:ℝ) ≤ (2:ℝ)^d := by
  exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := d))

theorem ef_interval_count_bound {d : ℕ} (hd : 2 ≤ d) :
    efIntervals d ≤ (2:ℝ)^(50*d) := by
  have hlog := Real.log_le_self (show (0:ℝ) ≤ 192*(d:ℝ) by positivity)
  have h12 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ d) (dim_pow d) 12
  calc
    efIntervals d ≤ 1000000*(2:ℝ)^(2*d)*(d:ℝ)^12*1024*(192*(d:ℝ)) := by
      unfold efIntervals
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (1000000*1024*192)*2^(2*d)*(d:ℝ)^12*d := by ring
    _ ≤ (2:ℝ)^38*2^(2*d)*((2:ℝ)^d)^12*2^d := by
      gcongr <;> first | exact dim_pow d | exact h12 | norm_num
    _ = (2:ℝ)^(38+2*d+d*12+d) := by rw [pow_add, pow_add, pow_add, pow_mul 2 d 12]
    _ ≤ (2:ℝ)^(50*d) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem ef_width_bound {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ efWidth d ∧ 9*efWidth d < (2:ℝ)^(2^(10*d) : ℕ) := by
  have hlog := Real.log_le_self (show (0:ℝ) ≤ 6*(d:ℝ) by positivity)
  constructor
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast show 1 ≤ 6*d by omega))
  · calc
      9*efWidth d ≤ 9*(64*(d:ℝ)*(6*d)) := by
        unfold efWidth
        gcongr
      _ = 3456*(d:ℝ)*d := by ring
      _ ≤ (2:ℝ)^12*2^d*2^d := by gcongr <;> first | exact dim_pow d | norm_num
      _ = (2:ℝ)^(12+d+d) := by rw [pow_add, pow_add]
      _ ≤ (2:ℝ)^(10*d) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ < (2:ℝ)^(2^(10*d) : ℕ) := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr Nat.lt_two_pow_self

theorem ef_initial_bound {d : ℕ} (hd : 2 ≤ d) :
    3 * efInitial d ≤ (2:ℝ)^(10*d) := by
  have hlog := Real.log_le_self (show (0:ℝ) ≤ d by positivity)
  calc
    3 * efInitial d ≤ 3*(32*(d:ℝ)*d) := by unfold efInitial; gcongr
    _ = 96*(d:ℝ)*d := by ring
    _ ≤ (2:ℝ)^7*2^d*2^d := by gcongr <;> first | exact dim_pow d | norm_num
    _ = (2:ℝ)^(7+d+d) := by rw [pow_add, pow_add]
    _ ≤ (2:ℝ)^(10*d) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- Numerical interval-cover data for a specified positive even count r on
    the genuine dyadic seed-8 windows. The profile and interval labels are
    finite. The centers and their ordering need not be effective. -/
structure HeightCover (r : ℕ) where
  profiles : Finset ℕ
  intervals : ℕ → Finset ℕ
  lowerEnd : ℕ → ℕ → ℝ
  logHeight : ℕ → ℝ
  widthFactor : ℝ
  nonnegative : 0 ≤ widthFactor
  width : 9*widthFactor < (2:ℝ)^(2^(10*(r+1)) : ℕ)
  profileCount : profiles.card ≤ 2^(4000*(r+1))
  intervalCount : ∀ p ∈ profiles, (intervals p).card ≤ 2^(50*(r+1))
  heightBounds : ∀ j, 6 ≤ j → windowCount j = r →
    (2:ℝ)^j ≤ 3*logHeight j ∧ logHeight j ≤ 3*(2:ℝ)^j
  covers : ∀ j, 6 ≤ j → windowCount j = r →
    (2:ℕ)^j < 2^(10*(r+1)) ∨
    ∃ p ∈ profiles, ∃ i ∈ intervals p,
      lowerEnd p i ≤ logHeight j ∧ logHeight j ≤ widthFactor * lowerEnd p i

/-- Assemble the finite input from the published interval parameters.
    The external argument still supplies the profiles, the height estimates,
    and the actual interval cover of the orbit. -/
noncomputable def HeightCover.ofEF {r : ℕ} (hr : 0 < r)
    (profiles : Finset ℕ) (intervals : ℕ → Finset ℕ)
    (a : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (profilesBound : profiles.card ≤ 2^(4000*(r+1)))
    (intervalsBound : ∀ p ∈ profiles, ((intervals p).card : ℝ) ≤ efIntervals (r+1))
    (growth : ∀ j, 6 ≤ j → windowCount j = r →
      (2:ℝ)^j ≤ 3*g j ∧ g j ≤ 3*(2:ℝ)^j)
    (cover : ∀ j, 6 ≤ j → windowCount j = r →
      g j < efInitial (r+1) ∨ ∃ p ∈ profiles, ∃ i ∈ intervals p,
        a p i ≤ g j ∧ g j ≤ efWidth (r+1)*a p i) : HeightCover r where
  profiles := profiles
  intervals := intervals
  lowerEnd := a
  logHeight := g
  widthFactor := efWidth (r+1)
  nonnegative := (ef_width_bound (by omega : 2 ≤ r+1)).1
  width := (ef_width_bound (by omega : 2 ≤ r+1)).2
  profileCount := profilesBound
  intervalCount p hp := by
    exact_mod_cast (intervalsBound p hp).trans (ef_interval_count_bound (by omega))
  heightBounds := growth
  covers j hj hcount := by
    rcases cover j hj hcount with h | h
    · left
      have hlow := (growth j hj hcount).1
      have hhi := ef_initial_bound (by omega : 2 ≤ r+1)
      exact_mod_cast calc (2:ℝ)^j ≤ 3*g j := hlow
                          _ < 3*efInitial (r+1) := by linarith
                          _ ≤ _ := hhi
    · exact Or.inr h

private def layer (r L : ℕ) :=
  (Finset.range L).filter fun j => 6 ≤ j ∧ windowCount j = r

/-- Bound on the size of one exact-count layer, combining the bounded
    exceptional low heights with the union of the profile intervals. -/
theorem layer_card {r : ℕ} (C : HeightCover r) (L : ℕ) :
    (layer r L).card ≤ 2^(4100*(r+1)) := by
  classical
  let d := r+1
  let b := 2^(10*d)
  let block (p i : ℕ) := (layer r L).filter fun j =>
    C.lowerEnd p i ≤ C.logHeight j ∧ C.logHeight j ≤ C.widthFactor*C.lowerEnd p i
  have blockSize (p i : ℕ) : (block p i).card ≤ b := by
    apply height_interval_card _ C.logHeight C.nonnegative C.width
    intro j hj
    obtain ⟨hj0,hb⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,hs,hr⟩ := Finset.mem_filter.mp hj0
    obtain ⟨hl,hu⟩ := C.heightBounds j hs hr
    exact ⟨hl,hu,hb⟩
  let region (p : ℕ) := (C.intervals p).biUnion (block p)
  have regionSize (p : ℕ) (hp : p ∈ C.profiles) : (region p).card ≤ 2^(60*d) := by
    calc (region p).card ≤ (C.intervals p).card*b :=
           Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => blockSize p i)
         _ ≤ 2^(50*d)*b := Nat.mul_le_mul_right b (C.intervalCount p hp)
         _ = 2^(60*d) := by dsimp [b]; rw [←pow_add]; congr 1; omega
  have total : (C.profiles.biUnion region).card ≤ 2^(4060*d) := by
    calc (C.profiles.biUnion region).card ≤ C.profiles.card*2^(60*d) :=
           Finset.card_biUnion_le_card_mul _ _ _ regionSize
         _ ≤ 2^(4000*d)*2^(60*d) := Nat.mul_le_mul_right _ C.profileCount
         _ = 2^(4060*d) := by rw [←pow_add]; congr 1; omega
  have sub : layer r L ⊆ Finset.range b ∪ C.profiles.biUnion region := by
    intro j hj
    obtain ⟨_,hs,hr⟩ := Finset.mem_filter.mp hj
    rcases C.covers j hs hr with h | ⟨p,hp,i,hi,hl,hu⟩
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (lt_trans Nat.lt_two_pow_self h))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p,hp,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hj,hl,hu⟩⟩⟩)
  have hsmall : b ≤ 2^(4060*d) := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
  calc (layer r L).card ≤ (Finset.range b ∪ C.profiles.biUnion region).card := Finset.card_le_card sub
       _ ≤ (Finset.range b).card+(C.profiles.biUnion region).card := Finset.card_union_le _ _
       _ ≤ 2^(4060*d)+2^(4060*d) := Nat.add_le_add (by simpa using hsmall) total
       _ = 2^(4060*d+1) := by rw [pow_succ]; omega
       _ ≤ 2^(4100*d) := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)

private theorem windowCount_pos {j : ℕ} (hj : 6 ≤ j) : 0 < windowCount j := by
  let n := 2^j
  have big : (2:ℕ)^6 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
  change 64 ≤ n at big
  have eq := OrbitWindow.evens_window_card n n
  have hjj : 2^(j+1)=n+n := by dsimp [n]; rw [pow_succ]; omega
  by_contra! hz
  change evens (2^(j+1)) - evens n ≤ 0 at hz
  rw [hjj,eq] at hz
  have empty : ((Finset.range n).filter (fun k => height (n+k) 8 % 2 = 0)) = ∅ := by
    apply Finset.card_eq_zero.mp
    omega
  have odd (k : ℕ) (hk : k<n) : height (n+k) 8 % 2 = 1 := by
    by_contra h
    have mem : k ∈ (Finset.range n).filter (fun k => height (n+k) 8 % 2 = 0) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,show height (n+k) 8 % 2 = 0 by omega⟩
    rw [empty] at mem
    simp at mem
  have := odd_run_bound n n odd
  omega

/-- A cover for every positive exact count implies the all-window budget
    used by the quantitative seed-8 prefix bound. -/
theorem budget_of_height_covers (covers : ∀ r > 0, Nonempty (HeightCover r)) (K L : ℕ) :
    (sparse K L).card ≤ budget K := by
  classical
  let strata := (Finset.range (K+1)).filter (0 < ·)
  have sub : sparse K L ⊆ Finset.range 6 ∪ strata.biUnion (fun r => layer r L) := by
    intro j hj
    obtain ⟨hjL,hK⟩ := Finset.mem_filter.mp hj
    by_cases hs : j<6
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hs)
    · have hpos := windowCount_pos (by omega : 6≤j)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨windowCount j,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hpos⟩,
        Finset.mem_filter.mpr ⟨hjL,by omega,rfl⟩⟩)
  have hstr : strata.card ≤ K+1 := by
    simpa [strata] using Finset.card_filter_le (Finset.range (K+1)) (0 < ·)
  have hcounts (r : ℕ) (hr : r ∈ strata) : (layer r L).card ≤ 2^(4100*(K+1)) := by
    obtain ⟨hrK,hpos⟩ := Finset.mem_filter.mp hr
    obtain ⟨C⟩ := covers r hpos
    exact (layer_card C L).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Finset.mem_range.mp hrK)))
  have hsum := Finset.card_biUnion_le_card_mul strata _ _ hcounts
  have hk : K+1 ≤ 2^(K+1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hsix : 6 ≤ 2^(K+1+4100*(K+1)) := calc
    6 ≤ 2^3 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc (sparse K L).card ≤ (Finset.range 6 ∪ strata.biUnion (fun r => layer r L)).card := Finset.card_le_card sub
       _ ≤ 6+(strata.biUnion (fun r => layer r L)).card := by simpa using Finset.card_union_le (Finset.range 6) _
       _ ≤ 6+2^(K+1)*2^(4100*(K+1)) :=
         Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ (hstr.trans hk))) _
       _ = 6+2^(K+1+4100*(K+1)) := by rw [pow_add 2 (K+1)]
       _ ≤ 2^(K+1+4100*(K+1)+1) := by rw [pow_succ]; omega
       _ ≤ budget K := Nat.pow_le_pow_right (by decide) (by omega)

theorem seed_loglog_from_covers (covers : ∀ r > 0, Nonempty (HeightCover r))
    {N : ℕ} (hN : 1 ≤ N) (large : 40002 ≤ Nat.log 2 (Nat.log 2 N)) :
    Nat.log 2 (Nat.log 2 N) * Nat.log 2 N ≤ 40000*evens N :=
  seed_loglog_from_budget (budget_of_height_covers covers) hN large

#print axioms height_interval_card
#print axioms HeightCover.ofEF
#print axioms budget_of_height_covers
#print axioms seed_loglog_from_covers

end Antihydra.QuantitativeCover
