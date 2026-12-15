import proofs.Antihydra.Modulus
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

namespace Antihydra
namespace Counting

/-- Complete ordered forests, represented in chronological preorder. -/
def forestWords : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => []
  | n+1, s+1 => (forestWords n s).map (false::·) ++ (forestWords n (s+3)).map (true::·)

private def slots : Option ℕ → Bool → Option ℕ
  | none, _ => none
  | some 0, _ => none
  | some (s+1), b => some (s+3*b.toNat)

private theorem dead (w : List Bool) : w.foldl slots none=none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem forest_mem {w : List Bool} (n s : ℕ) :
    w ∈ forestWords n s ↔ w.length=n ∧ w.foldl slots (some s)=some 0 := by
  induction n generalizing w s with
  | zero => cases s <;> cases w <;> simp [forestWords]
  | succ n ih =>
    cases s with
    | zero => cases w <;> simp [forestWords,slots,dead]
    | succ s =>
      cases w with
      | nil => simp [forestWords]
      | cons b w => cases b <;> simp [forestWords,ih,slots]

private theorem forest_nodup (n s : ℕ) : (forestWords n s).Nodup := by
  induction n generalizing s with
  | zero => cases s <;> simp [forestWords]
  | succ n ih =>
    cases s with
    | zero => simp [forestWords]
    | succ s =>
      apply List.Nodup.append
      · exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
      · exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
      · intro w ha hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        simp at hb

private def budget (s : ℕ) (w : List Bool) : Prop :=
  w.length=3*w.count true+s ∧ ∀ i<w.length, i<3*(w.take i).count true+s

private theorem budget_cons (b : Bool) (s : ℕ) (w : List Bool) :
    budget (s+1) (b::w) ↔ budget (s+3*b.toNat) w := by
  constructor
  · rintro ⟨tot,h⟩
    constructor
    · cases b <;> simp at tot ⊢ <;> omega
    · intro i hi
      have prev := h (i+1) (by simpa using hi)
      cases b <;> simp at prev ⊢ <;> omega
  · rintro ⟨tot,h⟩
    constructor
    · cases b <;> simp at tot ⊢ <;> omega
    · intro i hi
      cases i with
      | zero => simp
      | succ i =>
        have prev := h i (by simpa using hi)
        cases b <;> simp at prev ⊢ <;> omega

private theorem slots_spec (s : ℕ) (w : List Bool) :
    w.foldl slots (some s)=some 0 ↔ budget s w := by
  induction w generalizing s with
  | nil => simp [budget,eq_comm]
  | cons b w ih =>
    cases s with
    | zero =>
      simp only [List.foldl_cons,slots,dead,reduceCtorEq,false_iff]
      intro hh
      have := hh.2 0 (by simp)
      simp at this
    | succ s => rw [budget_cons, List.foldl_cons,slots,ih]

private theorem slots_tree (w : List Bool) :
    w.foldl slots (some 1)=some 0 ↔ treeCode w.reverse := by
  rw [slots_spec]
  simp only [budget,treeCode,List.length_reverse,List.count_reverse,List.drop_reverse]
  constructor
  · rintro ⟨tot,h⟩
    refine ⟨tot.symm,?_⟩
    intro t ht
    rw [show w.length-(w.length-t)=t by omega]
    have := h t ht; omega
  · rintro ⟨tot,h⟩
    refine ⟨tot.symm,?_⟩
    intro t ht
    have h' := h t ht
    rw [show w.length-(w.length-t)=t by omega] at h'
    omega

/-- The Raney number in a division-free binomial form. -/
def raney (s : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => (Nat.choose (3*j+s+2) (j+1):ℤ)-2*Nat.choose (3*j+s+2) j

private theorem raney_zero (j : ℕ) : raney 0 (j+1)=0 := by
  have eq := Nat.choose_succ_right_eq (3*j+2) j
  rw [show 3*j+2-j=2*(j+1) by omega] at eq
  rw [← mul_assoc] at eq
  have h := Nat.eq_of_mul_eq_mul_right (by omega : 0<j+1) eq
  simp only [raney,Nat.add_zero,h,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem raney_step (s j : ℕ) :
    raney (s+1) (j+1)=raney s (j+1)+raney (s+3) j := by
  cases j with
  | zero => simp [raney]
  | succ j =>
    let n := 3*j+s+5
    simp only [raney]
    rw [show 3*(j+1)+(s+1)+2=n+1 by dsimp [n]; omega,
        show 3*(j+1)+s+2=n by dsimp [n]; omega,
        show 3*j+(s+3)+2=n by dsimp [n]; omega,
        Nat.choose_succ_succ n (j+1), Nat.choose_succ_succ n j]
    push_cast
    ring

private theorem forest_gt (n s : ℕ) (h : n<s) : forestWords n s=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨len,h'⟩ := (forest_mem n s).mp hw
  have eq := ((slots_spec s w).mp h').1
  omega

/-- Exact forest count with `s` initial slots and `j` additional branch nodes. -/
theorem forest_length (s j : ℕ) : ((forestWords (3*j+s) s).length:ℤ)=raney s j := by
  induction j generalizing s with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,raney]
    induction s with
    | zero => decide
    | succ s ih => simp [forestWords,forest_gt s (s+3) (by omega),ih]
  | succ j ih =>
    induction s with
    | zero =>
      rw [raney_zero,show 3*(j+1)+0=(3*j+2)+1 by omega,forestWords]
      rfl
    | succ s is =>
      rw [raney_step,show 3*(j+1)+(s+1)=(3*(j+1)+s)+1 by omega,forestWords]
      have prev := ih (s+3)
      rw [show 3*j+(s+3)=3*(j+1)+s by omega] at prev
      simp [is,prev]


/-- Pending child slots after the first `k` rounds from seed 8. -/
def remaining (k : ℕ) : ℕ := 3*evens k+1-k

private theorem seed_slots (k : ℕ) (safe : ¬haltedBy k 8) :
    (bits k).reverse.foldl slots (some 1)=some (remaining k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have prev : ¬haltedBy k 8 := by rintro ⟨i,hi,neg⟩; exact safe ⟨i,by omega,neg⟩
    have hc : k≤3*evens k := by
      have hn : ¬credit k 8<0 := fun neg => prev ⟨k,le_rfl,neg⟩
      rw [credit_eq_evens] at hn; omega
    set b := 3*evens k-k with hb
    have eq : remaining k=b+1 := by unfold remaining; omega
    rw [bits,List.reverse_cons,List.foldl_append,ih prev,eq]
    change some (b+3*(height k 8%2==0).toNat) = some (remaining (k+1))
    unfold remaining
    by_cases h : height k 8%2=0
    · rw [show (height k 8%2==0).toNat=1 by simp [h],evens,if_pos h]
      congr 1; omega
    · rw [show (height k 8%2==0).toNat=0 by simp [h],evens,if_neg h]
      congr 1; omega

private theorem precision_take (w : List Bool) {k : ℕ} (hle : k≤w.length) :
    2^k ∣ numerator w.reverse ↔ w.take k=(bits k).reverse := by
  rw [precision_iff_seed_prefix _ _ (by simpa using hle)]
  change w.reverse.drop (w.reverse.length-k)=bits k ↔ _
  rw [List.length_reverse,← List.reverse_take]
  constructor
  · intro h; simpa using congrArg List.reverse h
  · intro h; simp [h]

/-- Enumerate all length-`k+m` chronological candidate words with the seed's
    `k`-digit prefix. The membership theorem below specifies its meaning. -/
def testedWords (k m : ℕ) : List (List Bool) :=
  (forestWords m (remaining k)).map (fun v => (bits k).reverse++v)

theorem tested_nodup (k m : ℕ) : (testedWords k m).Nodup :=
  (forest_nodup _ _).map (fun _ _ h => List.append_cancel_left h)

theorem tested_mem {k m : ℕ} (safe : ¬haltedBy k 8) (w : List Bool) :
    w ∈ testedWords k m ↔ w.length=k+m ∧ treeCode w.reverse ∧ 2^k ∣ numerator w.reverse := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hv⟩ := (forest_mem _ _).mp hv
    have hl : ((bits k).reverse++v).length=k+m := by simp [hm]
    refine ⟨hl, (slots_tree _).mp ?_,(precision_take _ (by omega)).mpr ?_⟩
    · rw [List.foldl_append,seed_slots k safe]; exact hv
    · rw [List.take_append_of_le_length (by simp)]
      simp
  · rintro ⟨hl,tc,pass⟩
    have hstart := (precision_take w (by omega)).mp pass
    let v := w.drop k
    have eq : (bits k).reverse++v=w := by rw [←hstart]; exact List.take_append_drop _ _
    refine List.mem_map.mpr ⟨v,(forest_mem _ _).mpr ⟨by simp [v,hl],?_⟩,eq⟩
    have h := (slots_tree _).mpr tc
    rw [←eq,List.foldl_append,seed_slots k safe] at h
    exact h

/-- Exact count of candidate encodings of `k+3*j+remaining k` nodes. -/
theorem tested_length (k j : ℕ) : ((testedWords k (3*j+remaining k)).length:ℤ)=raney (remaining k) j := by
  simpa [testedWords] using forest_length (remaining k) j

def passing (k N : ℕ) : Finset (List Bool) := (testedWords k (N-k)).toFinset

theorem passing_size (k j : ℕ) :
    ((passing k (k+(3*j+remaining k))).card:ℤ)=raney (remaining k) j := by
  simpa [passing,List.toFinset_card_of_nodup (tested_nodup _ _)] using tested_length k j

private theorem passing_subset {k l N : ℕ} (hkl : k≤l) (hlN : l≤N) (safe : ¬haltedBy l 8) :
    passing l N ⊆ passing k N := by
  have hsafe : ¬haltedBy k 8 := by rintro ⟨i,hi,neg⟩; exact safe ⟨i,by omega,neg⟩
  intro w hw
  simp only [passing,List.mem_toFinset] at hw ⊢
  obtain ⟨h1,h2,h3⟩ := (tested_mem safe _).mp hw
  exact (tested_mem hsafe _).mpr ⟨by omega,h2,(pow_dvd_pow 2 hkl).trans h3⟩

theorem sample_counts : (passing 64 166).card=4218258733307904777660 ∧
    (passing 65 166).card=969874670254512759660 ∧ (passing 66 166).card=755481322092988886472 := by
  have count64 : remaining 64=36 := by decide
  have count65 : remaining 65=38 := by decide
  have count66 : remaining 66=37 := by decide
  have a := passing_size 64 22
  have b := passing_size 65 21
  have c := passing_size 66 21
  rw [count64] at a
  rw [count65] at b
  rw [count66] at c
  have ha : raney 36 22=4218258733307904777660 := by simp only [raney,Nat.choose_eq_descFactorial_div_factorial]; decide
  have hb : raney 38 21=969874670254512759660 := by simp only [raney,Nat.choose_eq_descFactorial_div_factorial]; decide
  have hc : raney 37 21=755481322092988886472 := by simp only [raney,Nat.choose_eq_descFactorial_div_factorial]; decide
  rw [ha] at a; rw [hb] at b; rw [hc] at c
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩

theorem sample_exact_valuations :
    (passing 64 166 \ passing 65 166).card=3248384063053392018000 ∧
    (passing 65 166 \ passing 66 166).card=214393348161523873188 := by
  have hsafe : ¬haltedBy 99 8 := by simpa using seed64_safe 0
  have safe (k : ℕ) (h : k≤99) : ¬haltedBy k 8 := by rintro ⟨i,hi,hn⟩; exact hsafe ⟨i,by omega,hn⟩
  have s1 : passing 65 166 ⊆ passing 64 166 := passing_subset (by decide) (by decide) (safe 65 (by decide))
  have s2 : passing 66 166 ⊆ passing 65 166 := passing_subset (by decide) (by decide) (safe 66 (by decide))
  obtain ⟨a,b,c⟩ := sample_counts
  rw [Finset.card_sdiff s1,Finset.card_sdiff s2,a,b,c]
  decide

/-- The division-free recurrence agrees with the classical Raney quotient;
    multiplication leaves the empty-forest boundary unambiguous. -/
theorem raney_product (s j : ℕ) : ((3*j+s:ℕ):ℤ)*raney s j = (s:ℤ)*Nat.choose (3*j+s) j := by
  cases j with
  | zero => simp [raney]
  | succ j =>
    let n := 3*j+s+2
    have hn : n-j=2*j+s+2 := by dsimp [n]; omega
    have rel := Nat.choose_succ_right_eq n j
    rw [hn] at rel
    have h : (n.choose (j+1):ℤ)*((j:ℤ)+1) = (n.choose j:ℤ)*(2*(j:ℤ)+s+2) := by
      exact_mod_cast rel
    rw [show 3*(j+1)+s=n+1 by dsimp [n]; omega,Nat.choose_succ_succ n j]
    change ((n+1:ℕ):ℤ)*((n.choose (j+1):ℤ)-2*(n.choose j:ℤ)) = _
    push_cast
    have hn' : (n:ℤ)=3*(j:ℤ)+s+2 := by dsimp [n]; push_cast; ring
    rw [hn']
    calc _ = (s:ℤ)*((n.choose j:ℤ)+n.choose (j+1)) +
        3*((n.choose (j+1):ℤ)*(j+1)-(n.choose j:ℤ)*(2*(j:ℤ)+s+2)) := by ring
         _ = _ := by rw [h]; ring

private theorem complete_preorder (t : TernaryTree) : t.preorder.foldl slots (some 1)=some 0 :=
  (slots_tree _).mpr ((treeCode_iff_preorder _).mpr ⟨t,rfl⟩)

private theorem prefix_frame (t u : TernaryTree) (x y : List Bool)
    (eq : t.preorder++x=u.preorder++y) (le : t.preorder.length≤u.preorder.length) :
    t.preorder=u.preorder := by
  have ht := congrArg (List.take t.preorder.length) eq
  rw [List.take_append_of_le_length (le_refl _),List.take_length,List.take_append_of_le_length le] at ht
  let tail := u.preorder.drop t.preorder.length
  have whole : t.preorder++tail=u.preorder := by rw [ht]; exact List.take_append_drop _ _
  have h := complete_preorder u
  rw [←whole,List.foldl_append,complete_preorder t] at h
  have empty : tail=[] := by
    cases htail : tail with
    | nil => rfl
    | cons b w => rw [htail] at h; simp [List.foldl_cons,slots,dead] at h
  simpa [empty] using whole

private theorem same_first_tree (t u : TernaryTree) (x y : List Bool)
    (eq : t.preorder++x=u.preorder++y) : t.preorder=u.preorder := by
  rcases le_total t.preorder.length u.preorder.length with h | h
  · exact prefix_frame t u x y eq h
  · exact (prefix_frame u t y x eq.symm h).symm

/-- Candidate preorder words count individual ordered trees without duplication. -/
theorem preorder_injective : Function.Injective TernaryTree.preorder := by
  intro t
  induction t with
  | leaf => intro u h; cases u with
            | leaf => rfl
            | node a b c => simp [TernaryTree.preorder] at h
  | node a b c ia ib ic =>
    intro u h
    cases u with
    | leaf => simp [TernaryTree.preorder] at h
    | node d e f =>
      simp only [TernaryTree.preorder,List.cons.injEq,true_and,List.append_assoc] at h
      have hd := same_first_tree a d _ _ h
      obtain rfl := ia hd
      have h' := List.append_cancel_left h
      have he := same_first_tree b e _ _ h'
      obtain rfl := ib he
      obtain rfl := ic (List.append_cancel_left h')
      rfl

#print axioms tested_mem
#print axioms passing_size
#print axioms raney_product
#print axioms preorder_injective
#print axioms sample_counts
#print axioms sample_exact_valuations
end Counting
end Antihydra
