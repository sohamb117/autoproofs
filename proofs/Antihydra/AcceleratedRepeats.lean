import proofs.Antihydra.AcceleratedReturn

namespace Antihydra.AcceleratedRepeats

open AcceleratedReturn

/-- Ordered shifted-height parity bits together with an odd endpoint. -/
def follows : List Bool → ℕ → Prop
  | [], u => u%2 = 1
  | b::w, u => u%2 = b.toNat ∧ follows w (Z u)

/-- Numerator contributed by the parity bits in their order of occurrence. -/
def payload : List Bool → ℕ
  | [] => 0
  | b::w => 3^w.length*b.toNat + 2*payload w

def signal (w : List Bool) (u : ℕ) := (3^w.length-2^w.length)*u+payload w

private theorem step_eq (u : ℕ) : 2*Z u = 3*u+u%2 := by unfold Z; omega

private theorem follows_affine (w : List Bool) (u : ℕ) :
    follows w u ↔ ∃ v, v%2=1 ∧ 2^w.length*v = 3^w.length*u+payload w := by
  induction w generalizing u with
  | nil => simp [follows,payload]
  | cons b w ih =>
    rw [follows,ih]
    simp only [List.length_cons,pow_succ,payload]
    constructor
    · rintro ⟨hb,v,hv,he⟩
      refine ⟨v,hv,?_⟩
      calc _ = 2*(2^w.length*v) := by ring
           _ = 3^w.length*(2*Z u)+2*payload w := by rw [he]; ring
           _ = _ := by rw [step_eq,hb]; ring
    · rintro ⟨v,hv,he⟩
      have hb : u%2=b.toNat := by
        obtain ⟨t,ht⟩ := (show Odd ((3:ℕ)^w.length) from (by decide : Odd (3:ℕ)).pow)
        rw [ht] at he
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at he ⊢ <;>
          ring_nf at he <;> omega
      refine ⟨hb,v,hv,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc _ = 2^w.length*2*v := by ring
           _ = _ := he
           _ = 3^w.length*(2*Z u)+2*payload w := by rw [step_eq,hb]; ring
           _ = _ := by ring

theorem follows_endpoint (w : List Bool) (u : ℕ) (h : follows w u) :
    (Z^[w.length] u)%2=1 ∧ 2^w.length*(Z^[w.length] u) = 3^w.length*u+payload w := by
  induction w generalizing u with
  | nil => simpa [payload] using h
  | cons b w ih =>
    obtain ⟨hb,ht⟩ := h
    obtain ⟨hv,he⟩ := ih (Z u) ht
    simp only [List.length_cons,Function.iterate_succ_apply,pow_succ,payload]
    refine ⟨hv,?_⟩
    calc _ = 2*(2^w.length*(Z^[w.length] (Z u))) := by ring
         _ = 3^w.length*(2*Z u)+2*payload w := by rw [he]; ring
         _ = _ := by rw [step_eq,hb]; ring

private theorem add_signal (w : List Bool) (u : ℕ) :
    2^w.length*u+signal w u=3^w.length*u+payload w := by
  have h : 2^w.length ≤ 3^w.length := Nat.pow_le_pow_left (by decide) _
  unfold signal
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right u h
  omega

theorem follows_iff_dvd (w : List Bool) (u : ℕ) (hu : u%2=1) :
    follows w u ↔ 2^(w.length+1) ∣ signal w u := by
  rw [follows_affine,pow_succ]
  have hd := add_signal w u
  constructor
  · rintro ⟨v,hv,he⟩
    have hge : u ≤ v := by
      exact Nat.le_of_mul_le_mul_left (show 2^w.length*u ≤ 2^w.length*v by omega) (by positivity)
    have h : 2 ∣ v-u := by omega
    obtain ⟨t,ht⟩ := h
    use t
    have hz : 2^w.length*(v-u)=signal w u := by rw [Nat.mul_sub]; omega
    rw [←hz,ht]
    ring
  · rintro ⟨t,ht⟩
    exact ⟨u+2*t,by omega,by rw [←hd,ht]; ring⟩

private theorem signal_pos {w : List Bool} (hw : 0 < w.length) {u : ℕ} (hu : u%2=1) :
    0 < signal w u := by
  have hp : (2:ℕ)^w.length < 3^w.length := Nat.pow_lt_pow_left (by decide) hw.ne'
  exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _

theorem signal_transfer (w : List Bool) (u : ℕ) (h : follows w u) :
    2^w.length*signal w (Z^[w.length] u) = 3^w.length*signal w u := by
  have he := (follows_endpoint w u h).2
  have hp : 2^w.length ≤ 3^w.length := Nat.pow_le_pow_left (by decide) _
  unfold signal
  let D := 3^w.length-2^w.length
  change 2^w.length*(D*(Z^[w.length] u)+payload w) = 3^w.length*(D*u+payload w)
  have hD : 2^w.length+D=3^w.length := by dsimp [D]; omega
  calc _ = D*(2^w.length*(Z^[w.length] u))+2^w.length*payload w := by ring
       _ = D*(3^w.length*u)+(2^w.length+D)*payload w := by rw [he]; ring
       _ = _ := by rw [hD]; ring

private theorem val_transfer {w : List Bool} (hw : 0<w.length) {u : ℕ}
    (hu : u%2=1) (h : follows w u) :
    w.length+padicValNat 2 (signal w (Z^[w.length] u)) = padicValNat 2 (signal w u) := by
  have hv := (follows_endpoint w u h).1
  have ht := congrArg (padicValNat 2) (signal_transfer w u h)
  have odd3 : ¬2 ∣ 3^w.length := by
    have hm : 3^w.length%2=1 := by simp [Nat.pow_mod]
    omega
  simpa only [padicValNat.mul (by positivity : (2:ℕ)^w.length≠0) (signal_pos hw hv).ne',
    padicValNat.mul (by positivity : (3:ℕ)^w.length≠0) (signal_pos hw hu).ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd odd3, zero_add] using ht

def repeats (w : List Bool) : ℕ → ℕ → Prop
  | 0, _ => True
  | m+1, u => follows w u ∧ repeats w m (Z^[w.length] u)

private theorem signal_even (w : List Bool) {u : ℕ} (hu : u%2=1) :
    2 ∣ signal (true::w) u := by
  have h := add_signal (true::w) u
  simp only [List.length_cons,pow_succ,payload,Bool.toNat_true,mul_one] at h
  obtain ⟨t,ht⟩ := (show Odd ((3:ℕ)^w.length) from (by decide : Odd (3:ℕ)).pow)
  rw [ht] at h
  ring_nf at h
  omega

theorem repeats_iff_valuation (w : List Bool) (m u : ℕ) (hu : u%2=1) :
    repeats (true::w) m u ↔ m*(true::w).length+1 ≤ padicValNat 2 (signal (true::w) u) := by
  let W := true::w
  have hw : 0<W.length := by simp [W]
  change repeats W m u ↔ m*W.length+1 ≤ padicValNat 2 (signal W u)
  induction m generalizing u with
  | zero =>
    simp only [repeats,zero_mul,zero_add,true_iff]
    apply (padicValNat_dvd_iff_le (p:=2) (signal_pos hw hu).ne').mp
    simpa [W] using signal_even w hu
  | succ m ih =>
    have branch : follows W u ↔ W.length+1 ≤ padicValNat 2 (signal W u) :=
      (follows_iff_dvd W u hu).trans (padicValNat_dvd_iff_le (p:=2) (signal_pos hw hu).ne')
    simp only [repeats,Nat.succ_mul]
    constructor
    · rintro ⟨hb,hr⟩
      have h := (ih _ (follows_endpoint W u hb).1).mp hr
      have he := val_transfer hw hu hb
      omega
    · intro hz
      have hb := branch.mpr (by omega)
      refine ⟨hb,(ih _ (follows_endpoint W u hb).1).mpr ?_⟩
      have he := val_transfer hw hu hb
      omega

/-- Encode a list of nonnegative excess depths. An entry b stands for depth b+1. -/
def encode : List ℕ → List Bool
  | [] => []
  | b::w => true :: (List.replicate b false ++ encode w)

theorem encode_length (w : List ℕ) : (encode w).length = (w.map (·+1)).sum := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [encode,ih]; omega

/-- Actual prescribed positive depths under the odd-to-odd return map. -/
def returns : List ℕ → ℕ → Prop
  | [], _ => True
  | b::w, u => depth u=b+1 ∧ returns w (ret u)

private theorem follows_encode_start {u : ℕ} (w : List ℕ) (h : follows (encode w) u) :
    u%2=1 := by cases w with
    | nil => exact h
    | cons b w => exact h.1

private theorem follows_zeros (b : ℕ) (w : List Bool) (u : ℕ) :
    follows (List.replicate b false ++ w) u ↔
      (∀ i<b, (Z^[i] u)%2=0) ∧ follows w (Z^[b] u) := by
  induction b generalizing u with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ,List.cons_append,follows,ih]
    simp only [Bool.toNat_false,Function.iterate_succ_apply]
    constructor
    · rintro ⟨ha,ht,hw⟩
      refine ⟨fun i hi => ?_,hw⟩
      cases i with
      | zero => exact ha
      | succ i => exact ht i (by omega)
    · rintro ⟨ht,hw⟩
      exact ⟨ht 0 (by omega),fun i hi => ht (i+1) (by omega),hw⟩

private theorem follows_cons_encode (b : ℕ) (w : List ℕ) (u : ℕ) (hu : u%2=1) :
    follows (encode (b::w)) u ↔ depth u=b+1 ∧ follows (encode w) (ret u) := by
  rw [encode,follows,follows_zeros]
  constructor
  · rintro ⟨_,hz,hw⟩
    have he : (Z^[b+1] u)%2=1 := follows_encode_start w hw
    have hd : depth u=b+1 := by
      rcases lt_trichotomy (depth u) (b+1) with h|h|h
      · have hpos := depth_pos hu
        obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hh := hz i (by omega)
        change (Z^[i+1] u)%2=0 at hh
        rw [show i+1=depth u by omega,iterate_depth hu] at hh
        have := ret_odd u
        omega
      · exact h
      · have := iterate_even hu (by omega : 0<b+1) h
        omega
    refine ⟨hd,?_⟩
    change follows (encode w) (Z^[b+1] u) at hw
    rwa [←hd,iterate_depth hu] at hw
  · rintro ⟨hd,hw⟩
    refine ⟨hu,fun i hi => ?_,?_⟩
    · change (Z^[i+1] u)%2=0
      exact iterate_even hu (by omega : 0<i+1) (by omega)
    · change follows (encode w) (Z^[b+1] u)
      rwa [←hd,iterate_depth hu]

theorem follows_encode (w : List ℕ) (u : ℕ) (hu : u%2=1) :
    follows (encode w) u ↔ returns w u := by
  induction w generalizing u with
  | nil => exact iff_true_intro hu
  | cons b w ih => rw [follows_cons_encode b w u hu,returns,ih _ (ret_odd u)]

theorem return_endpoint (w : List ℕ) (u : ℕ) (hu : u%2=1) (h : returns w u) :
    Z^[(encode w).length] u = ret^[w.length] u := by
  induction w generalizing u with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨hd,ht⟩ := h
    have hl : (encode (b::w)).length=(encode w).length+(b+1) := by
      simp [encode]; omega
    rw [hl,Function.iterate_add_apply,←hd,iterate_depth hu,ih _ (ret_odd _) ht]
    rfl

def returnsRepeat (w : List ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | m+1, u => returns w u ∧ returnsRepeat w m (ret^[w.length] u)

private theorem ret_iterate_odd (s u : ℕ) (hu : u%2=1) : (ret^[s] u)%2=1 := by
  cases s with
  | zero => exact hu
  | succ s => rw [Function.iterate_succ_apply']; exact ret_odd _

private theorem repeats_iff_returns (w : List ℕ) (m u : ℕ) (hu : u%2=1) :
    repeats (encode w) m u ↔ returnsRepeat w m u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [repeats,returnsRepeat,follows_encode w u hu]
    apply and_congr_right
    intro h
    rw [return_endpoint w u hu h,ih _ (ret_iterate_odd _ _ hu)]

/-- Exact maximum number of consecutive copies of any nonempty positive-depth word. -/
theorem returnsRepeat_iff (b : ℕ) (w : List ℕ) (m u : ℕ) (hu : u%2=1) :
    returnsRepeat (b::w) m u ↔
      m ≤ (padicValNat 2 (signal (encode (b::w)) u)-1)/(encode (b::w)).length := by
  rw [←repeats_iff_returns _ _ _ hu]
  change repeats (true::_) m u ↔ _
  rw [repeats_iff_valuation _ m u hu,Nat.le_div_iff_mul_le (by simp [encode])]
  have hv := (repeats_iff_valuation (List.replicate b false ++ encode w) 0 u hu).mp trivial
  simp only [zero_mul,zero_add] at hv
  change m*(encode (b::w)).length+1 ≤ padicValNat 2 (signal (encode (b::w)) u) ↔
    m*(encode (b::w)).length ≤ padicValNat 2 (signal (encode (b::w)) u)-1
  change 1≤padicValNat 2 (signal (encode (b::w)) u) at hv
  omega

/-- At u=7 the block of actual depths (1,1,2) repeats exactly twice. -/
theorem seed7_first_repeats (m : ℕ) : returnsRepeat [0,0,1] m 7 ↔ m≤2 := by
  rw [returnsRepeat_iff _ _ _ _ (by decide)]
  have h : signal (encode [0,0,1]) 7 = 2^9 := by decide
  rw [h,padicValNat.prime_pow]
  rfl

private theorem payload_bound (w : List Bool) : payload w+2^w.length ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [payload,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero] <;> omega

private theorem signal_upper (w : List Bool) (u : ℕ) :
    signal w u < (u+1)*3^w.length := by
  have h := payload_bound w
  have hp : 0 < (2:ℕ)^w.length := by positivity
  have hd := add_signal w u
  rw [Nat.add_mul,one_mul,Nat.mul_comm u] 
  omega

/-- A square of total single-copy depth A forces a lower bound on the starting state. -/
theorem square_size (b : ℕ) (w : List ℕ) (u : ℕ) (hu : u%2=1)
    (hr : returnsRepeat (b::w) 2 u) :
    2^(2*(encode (b::w)).length+1) < (u+1)*3^(encode (b::w)).length := by
  let W := encode (b::w)
  have hw : 0<W.length := by simp [W,encode]
  have hb := (repeats_iff_returns _ _ _ hu).mpr hr
  have hv := (repeats_iff_valuation (List.replicate b false ++ encode w) 2 u hu).mp hb
  have hd : 2^(2*W.length+1) ∣ signal W u :=
    (padicValNat_dvd_iff_le (p:=2) (signal_pos hw hu).ne').mpr hv
  exact (Nat.le_of_dvd (signal_pos hw hu) hd).trans_lt (signal_upper W u)

/-- All immediately repeated accelerated-depth prefixes of seed 7 have depth at most 4. -/
theorem seed7_square_limit (b : ℕ) (w : List ℕ) (hr : returnsRepeat (b::w) 2 7) :
    (encode (b::w)).length ≤ 4 := by
  have h := square_size b w 7 (by decide) hr
  let A := (encode (b::w)).length
  change 2^(2*A+1)<8*3^A at h
  rw [pow_succ,pow_mul] at h
  norm_num at h
  have grow (n : ℕ) (hn : 5≤n) : 4*3^n ≤ 4^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ,pow_succ]; omega
  by_contra! hA
  have := grow A hA
  omega

/-- No immediately repeated prefix costs credit to seed 7 over a full copy. -/
theorem seed7_square_credit (b : ℕ) (w : List ℕ) (hr : returnsRepeat (b::w) 2 7) :
    ((b::w).map (·+1)).sum ≤ 3*(b::w).length := by
  have h := seed7_square_limit b w hr
  rw [encode_length] at h
  cases w with
  | nil =>
    have he : depth 7=b+1 := hr.1.1
    have h1 : depth 7=1 := by
      unfold depth
      change padicValNat 2 (2^1*11)=1
      rw [padicValNat.mul (by decide) (by decide),padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣11)]
    simp at he ⊢
    omega
  | cons c w =>
    simp only [List.length_cons]
    omega

/-- A witness endpoint proves the actual accelerated orbit value without evaluating valuations. -/
theorem returns_to (w : List ℕ) (u v : ℕ) (hu : u%2=1) (hv : v%2=1)
    (he : 2^(encode w).length*v=3^(encode w).length*u+payload (encode w)) :
    ret^[w.length] u=v := by
  have hb := (follows_affine (encode w) u).mpr ⟨v,hv,he⟩
  have h := (follows_endpoint _ _ hb).2
  rw [return_endpoint _ _ hu ((follows_encode _ _ hu).mp hb)] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(encode w).length) (h.trans he.symm)

theorem seed7_return19 : ret^[19] 7 = 7634069 := by
  let w : List ℕ := [0,0,1,0,0,1,1,3,0,0,2,1,1,1,0,2,2,0,0]
  exact returns_to w 7 7634069 (by decide) (by decide) (by decide)

/-- The nineteenth seed-7 return starts exactly two consecutive depth-six returns. -/
theorem seed7_depth_six_pair (m : ℕ) : returnsRepeat [5] m (ret^[19] 7) ↔ m≤2 := by
  rw [seed7_return19,returnsRepeat_iff _ _ _ _ (by decide)]
  have hs : signal (encode [5]) 7634069=2^13*619709 := by decide
  rw [hs,padicValNat.mul (by decide) (by decide),padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬2∣619709)]
  rfl

/-- Anywhere after the seed, a repeated return word of single-copy depth A after
    a prefix of depth t satisfies 2^(t+m*A+1) < 8*3^(t+A). -/
theorem seed7_periodic_prefix (pre : List ℕ) (b : ℕ) (w : List ℕ) (m : ℕ)
    (hp : returns pre 7) (hr : returnsRepeat (b::w) m (ret^[pre.length] 7)) :
    2^((encode pre).length+m*(encode (b::w)).length+1) <
      8*3^((encode pre).length+(encode (b::w)).length) := by
  let t := (encode pre).length
  let W := encode (b::w)
  let u := ret^[pre.length] 7
  have hu : u%2=1 := ret_iterate_odd _ _ (by decide)
  have hpre := (follows_endpoint _ _ ((follows_encode _ _ (by decide : 7%2=1)).mpr hp)).2
  rw [return_endpoint _ _ (by decide) hp] at hpre
  have pu := payload_bound (encode pre)
  have hgrowth : 2^t*(u+1)≤8*3^t := by
    change 2^t*u=3^t*7+payload (encode pre) at hpre
    change payload (encode pre)+2^t≤3^t at pu
    rw [Nat.mul_add,mul_one]; omega
  have hw : 0<W.length := by simp [W,encode]
  have hv := (repeats_iff_valuation _ m _ hu).mp ((repeats_iff_returns _ _ _ hu).mpr hr)
  have hd : 2^(m*W.length+1) ∣ signal W u :=
    (padicValNat_dvd_iff_le (p:=2) (signal_pos hw hu).ne').mpr hv
  have hs := (Nat.le_of_dvd (signal_pos hw hu) hd).trans_lt (signal_upper W u)
  have hh := Nat.mul_lt_mul_of_pos_left hs (by positivity : 0<2^t)
  have hlast := Nat.mul_le_mul_right (3^W.length) hgrowth
  change 2^(t+m*W.length+1)<8*3^(t+W.length)
  rw [Nat.add_assoc,pow_add (2:ℕ) t,pow_add (3:ℕ) t]
  exact hh.trans_le (by simpa only [Nat.mul_assoc] using hlast)

#print axioms seed7_periodic_prefix
#print axioms seed7_depth_six_pair
#print axioms seed7_square_credit
#print axioms seed7_square_limit
#print axioms returnsRepeat_iff
#print axioms seed7_first_repeats

end Antihydra.AcceleratedRepeats
