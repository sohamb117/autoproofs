import proofs.Antihydra.Proof
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

namespace Antihydra

/-- The first `i` chronological digits, still stored newest-first. -/
private def firstRounds (w : List Bool) (i : ℕ) : List Bool := w.drop (w.length - i)

private theorem firstRounds_old (u p : List Bool) {i : ℕ} (hi : i ≤ p.length) :
    firstRounds (u++p) i = firstRounds p i := by
  unfold firstRounds
  rw [List.length_append, show u.length+p.length-i = u.length+(p.length-i) by omega,
    List.drop_append]

private theorem firstRounds_seed (k i : ℕ) (hi : i ≤ k) : firstRounds (bits k) i = bits i := by
  have dropSeed (n j : ℕ) (hj : j ≤ n) : (bits n).drop j = bits (n-j) := by
    induction j generalizing n with
    | zero => simp
    | succ j ih =>
      cases n with
      | zero => omega
      | succ n => simp [bits,ih n (by omega)]
  unfold firstRounds
  rw [bits_length,dropSeed _ _ (by omega),show k-(k-i)=i by omega]

private theorem orbit_count (n : ℕ) : (bits n).count true = evens n := by
  induction n with
  | zero => decide
  | succ n ih => by_cases h : height n 8 % 2 = 0 <;> simp [bits,evens,h,ih]

private def openPrefix (p : List Bool) : Prop :=
  ∀ i ≤ p.length, i ≤ 3*(firstRounds p i).count true

private theorem open_seed_iff (k : ℕ) : openPrefix (bits k) ↔ ¬haltedBy k 8 := by
  constructor
  · rintro h ⟨i,hi,neg⟩
    have hc := h i (by simpa using hi)
    rw [firstRounds_seed k i hi,orbit_count] at hc
    rw [credit_eq_evens] at neg
    omega
  · intro safe i hi
    rw [bits_length] at hi
    rw [firstRounds_seed k i hi, orbit_count]
    have hn : ¬credit i 8<0 := fun hh => safe ⟨i,hi,hh⟩
    rw [credit_eq_evens] at hn
    omega

private theorem divisible_extend (k : ℕ) (u p : List Bool) (hp : k ≤ p.length) :
    2^k ∣ numerator (u++p) ↔ 2^k ∣ numerator p := by
  induction u with
  | nil => simp
  | cons b u ih =>
    have hk : k ≤ (u++p).length := by simp; omega
    have hd : 2^k ∣ 2^(u++p).length * b.toNat :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) _
    have cop : Nat.Coprime (2^k) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
    simp only [List.cons_append,numerator]
    rw [Nat.dvd_add_left hd]
    constructor
    · exact fun h => ih.mp (cop.dvd_of_dvd_mul_left h)
    · exact fun h => dvd_mul_of_dvd_right (ih.mpr h) _

theorem precision_iff_seed_prefix (w : List Bool) (k : ℕ) (hk : k ≤ w.length) :
    2^k ∣ numerator w ↔ firstRounds w k = bits k := by
  let u := w.take (w.length-k)
  let p := firstRounds w k
  have hp : p.length=k := by dsimp [p,firstRounds]; simp; omega
  have hu : u++p=w := List.take_append_drop _ _
  calc 2^k ∣ numerator w ↔ 2^k ∣ numerator p := by
         rw [← hu]; exact divisible_extend _ _ _ hp.ge
       _ ↔ p=bits k := by rw [← hp]; exact valid_iff_seed_word p

private theorem open_internal_nodes (p : List Bool) (op : openPrefix p) (j : ℕ) :
    openPrefix (List.replicate j true ++ p) := by
  let u := List.replicate j true
  intro i hi
  change i ≤ 3*(firstRounds (u++p) i).count true
  by_cases h : i ≤ p.length
  · rw [firstRounds_old _ _ h]
    exact op _ h
  · have base := op p.length le_rfl
    simp [firstRounds] at base
    have hlen : u.length=j := by simp [u]
    have hpre : (u++p).length-i ≤ u.length := by simp [hlen]; omega
    unfold firstRounds
    rw [List.drop_append_of_le_length hpre]
    simp [u,List.drop_replicate] at *
    omega

private theorem fill_leaves (p : List Bool) (op : openPrefix p) :
    treeCode (List.replicate (3*p.count true+1-p.length) false ++ p) := by
  let c := 3*p.count true+1-p.length
  let u := List.replicate c false
  have base := op p.length le_rfl
  simp [firstRounds] at base
  have hlen : (u++p).length=3*p.count true+1 := by simp [u,c]; omega
  change treeCode (u++p)
  constructor
  · rw [hlen]; simp [u,List.count_replicate]
  · intro i hi
    change i ≤ 3*(firstRounds (u++p) i).count true
    by_cases h : i ≤ p.length
    · rw [firstRounds_old _ _ h]
      exact op _ h
    · have hpre : (u++p).length-i ≤ u.length := by simp; omega
      simp only [firstRounds, List.drop_append_of_le_length hpre, List.count_append]
      simp [u,List.drop_replicate,List.count_replicate]
      omega

/-- The exact size spectrum of full trees surviving a fixed dyadic modulus.
    Only trees longer than the tested prefix are counted. -/
theorem fixed_modulus_spectrum {k N : ℕ} (hkN : k < N) :
    (∃ t : TernaryTree, t.preorder.length=N ∧ 2^k ∣ numerator t.preorder.reverse) ↔
    ¬haltedBy k 8 ∧ ∃ j : ℕ, N=3*evens k+1+3*j := by
  constructor
  · rintro ⟨t,hlen,hd⟩
    let w := t.preorder.reverse
    have hw : w.length=N := by simpa [w] using hlen
    have tc : treeCode w := (treeCode_iff_preorder w).mpr ⟨t,rfl⟩
    have hpref := (precision_iff_seed_prefix w k (by omega)).mp hd
    let u := w.take (w.length-k)
    have hu : u++bits k=w := by rw [← hpref]; exact List.take_append_drop _ _
    constructor
    · apply (open_seed_iff _).mp
      intro i hi
      have hle : i ≤ k := by simpa using hi
      have bound := tc.2 i (by omega)
      change i ≤ 3*(firstRounds w i).count true at bound
      rwa [← hu, firstRounds_old _ _ hi] at bound
    · use u.count true
      have eq := tc.1
      have hc : w.count true=u.count true+evens k := by rw [← hu,List.count_append,orbit_count]
      omega
  · rintro ⟨safe,j,rfl⟩
    let u := List.replicate j true
    let p := u++bits k
    let z := List.replicate (3*p.count true+1-p.length) false
    let w := z++p
    have op : openPrefix p := open_internal_nodes _ ((open_seed_iff _).mpr safe) _
    have tc : treeCode w := fill_leaves p op
    have cnt : w.count true = j+evens k := by simp [w,z,p,u,orbit_count,List.count_replicate]
    obtain ⟨t, ht⟩ := (treeCode_iff_preorder w).mp tc
    refine ⟨t,?_,?_⟩
    · have hl : t.preorder.length=w.length := by simpa using congrArg List.length ht
      have eq := tc.1
      omega
    · rw [ht]
      have eq : w=(z++u)++bits k := by simp [w,p,List.append_assoc]
      rw [eq,divisible_extend _ _ _ (by simp)]
      rw [numerator_bits]; exact dvd_mul_right _ _

#print axioms fixed_modulus_spectrum

private theorem open_branch_cons {p : List Bool} (op : openPrefix p) (b : Bool)
    (ok : (b::p).length ≤ 3*(b::p).count true) : openPrefix (b::p) := by
  intro i hi
  by_cases h : i ≤ p.length
  · have eq : firstRounds (b::p) i = firstRounds p i := firstRounds_old [b] p h
    rw [eq]; exact op _ h
  · have eq : i=(b::p).length := by simp at hi ⊢; omega
    simpa [firstRounds,eq] using ok

/-- Reverse chronological encoding, with one branching node per triple. -/
private def triple (a : Fin 3) : List Bool :=
  [a == 0, a == 1, a == 2]

private def encodeDigits (s : List (Fin 3)) : List Bool := s.flatMap triple

private theorem code_length (s : List (Fin 3)) : (encodeDigits s).length=3*s.length := by
  induction s with
  | nil => decide
  | cons a s ih => simp [encodeDigits,triple] at ih ⊢; omega

private theorem code_count (s : List (Fin 3)) : (encodeDigits s).count true=s.length := by
  induction s with
  | nil => decide
  | cons a s ih =>
    change ((triple a)++encodeDigits s).count true=s.length+1
    rw [List.count_append,ih]
    fin_cases a <;> simp [triple] <;> omega

private theorem encode_injective : Function.Injective encodeDigits := by
  intro s
  induction s with
  | nil =>
    intro u eq
    have h := congrArg List.length eq
    rw [code_length,code_length] at h
    simpa using (show u.length=0 by simpa using h.symm)
  | cons a s ih =>
    intro u eq
    cases u with
    | nil => have h := congrArg List.length eq; simp [code_length] at h
    | cons b u =>
      change triple a++encodeDigits s=triple b++encodeDigits u at eq
      have htake := congrArg (List.take 3) eq
      have ha : a=b := by
        fin_cases a <;> fin_cases b <;> simp [triple] at htake ⊢
      subst b
      exact congrArg (List.cons a) (ih (List.append_cancel_left eq))

private theorem triple_open (p : List Bool) (op : openPrefix p)
    (buffer : p.length+2 ≤ 3*p.count true) (a : Fin 3) : openPrefix (triple a++p) := by
  let x := a==2
  let y := a==1
  let z := a==0
  have h1 : openPrefix (x::p) := open_branch_cons op x (by cases x <;> simp <;> omega)
  have h2 : openPrefix (y::x::p) := open_branch_cons h1 y
    (by cases x <;> cases y <;> simp <;> omega)
  exact open_branch_cons h2 z (by dsimp only [x,y,z]; fin_cases a <;> simp <;> omega)

private theorem encoded_open (p : List Bool) (op : openPrefix p)
    (buffer : p.length+2 ≤ 3*p.count true) (s : List (Fin 3)) : openPrefix (encodeDigits s++p) := by
  induction s with
  | nil => simpa [encodeDigits] using op
  | cons a s ih =>
    have newBuffer : (encodeDigits s++p).length+2 ≤ 3*(encodeDigits s++p).count true := by
      simp [code_length,code_count]; omega
    simpa [encodeDigits,List.append_assoc] using triple_open _ ih newBuffer a

/-- All continuations of this prefix pass `k` bits and fail at `k+2`.
    The spare two units allow any order of a branching node and two leaves. -/
private theorem divergent_prefix {k : ℕ} (safe : ¬haltedBy k 8) : ∃ p : List Bool,
    openPrefix p ∧ p.length+2 ≤ 3*p.count true ∧ p.count true=evens k+2 ∧
    ∀ v, 2^k ∣ numerator (v++p) ∧ ¬2^(k+2) ∣ numerator (v++p) := by
  let b := !(height (k+1) 8%2==0)
  let q := b::true::bits k
  let u := List.replicate (if b then 0 else 1) true
  let p := u++q
  have op := (open_seed_iff k).mpr safe
  have bal := op k (by simp)
  rw [firstRounds_seed k k le_rfl,orbit_count] at bal
  have one : openPrefix (true::bits k) := open_branch_cons op true (by simp [orbit_count]; omega)
  have oq : openPrefix q := open_branch_cons one b (by cases b <;> simp [orbit_count] <;> omega)
  refine ⟨p,open_internal_nodes q oq _, ?_,?_,?_⟩
  · dsimp only [p,u,q]; cases b <;> simp [orbit_count] <;> omega
  · dsimp only [p,u,q]; cases b <;> simp [orbit_count]
  · intro v
    have eq : v++p=(v++u)++q := by simp [p,List.append_assoc]
    rw [eq]
    constructor
    · rw [show (v++u)++q=((v++u)++[b,true])++bits k by simp [q,List.append_assoc],
          divisible_extend _ _ _ (by simp),numerator_bits]
      exact dvd_mul_right _ _
    · rw [divisible_extend _ _ _ (by simp [q])]
      intro hd
      have lq : q.length=k+2 := by simp [q]
      have matchDigits := (valid_iff_seed_word q).mp (by rwa [lq])
      rw [lq] at matchDigits
      change b::true::bits k=(height (k+1) 8%2==0)::_ at matchDigits
      have bad := (List.cons.inj matchDigits).1
      simp [b] at bad

/-- At each of these sizes there are at least `3^j` distinct false trees:
    the injection assigns each ternary string of length `j` its own tree. -/
theorem exponentially_many_false_trees (k j : ℕ) (safe : ¬haltedBy k 8) :
    ∃ f : (Fin j → Fin 3) → TernaryTree, Function.Injective f ∧ ∀ s,
      (f s).preorder.length=3*evens k+7+3*j ∧
      2^k ∣ numerator (f s).preorder.reverse ∧ ¬2^(k+2) ∣ numerator (f s).preorder.reverse := by
  obtain ⟨p,op,buf,pc,divergent⟩ := divergent_prefix safe
  let z := List.replicate (3*p.count true+1-p.length) false
  let data (s : Fin j → Fin 3) := encodeDigits (List.ofFn s)
  let w (s : Fin j → Fin 3) := z++(data s++p)
  have dl (s : Fin j → Fin 3) : (data s).length=3*j := by simp [data,code_length]
  have dc (s : Fin j → Fin 3) : (data s).count true=j := by simp [data,code_count]
  have tc (s : Fin j → Fin 3) : treeCode (w s) := by
    have h := fill_leaves (data s++p) (encoded_open p op buf (List.ofFn s))
    have c : 3*(data s++p).count true+1-(data s++p).length=3*p.count true+1-p.length := by
      simp [dl,dc]; omega
    rw [c] at h
    exact h
  choose f hf using fun s => (treeCode_iff_preorder _).mp (tc s)
  refine ⟨f,?_,?_⟩
  · intro s t eq
    have h := congrArg (fun t : TernaryTree => t.preorder.reverse) eq
    change (f s).preorder.reverse=(f t).preorder.reverse at h
    rw [hf,hf] at h
    change z++(data s++p)=z++(data t++p) at h
    exact List.ofFn_injective (encode_injective (List.append_cancel_right (List.append_cancel_left h)))
  · intro s
    have l : (f s).preorder.length=(w s).length := by simpa using congrArg List.length (hf s)
    have count : (w s).count true=j+p.count true := by simp [w,z,dc,List.count_replicate]
    have total := (tc s).1
    refine ⟨by omega,?_⟩
    rw [hf]; simpa [w,List.append_assoc] using divergent (z++data s)

theorem false_trees_two_extra_bits (k j : ℕ) (safe : ¬haltedBy k 8) :
    ∃ t : TernaryTree, t.preorder.length=3*evens k+7+3*j ∧
      2^k ∣ numerator t.preorder.reverse ∧ ¬2^(k+2) ∣ numerator t.preorder.reverse := by
  obtain ⟨f,_,cert⟩ := exponentially_many_false_trees k j safe
  exact ⟨_,cert (fun _ => 0)⟩

/-- No fixed dyadic precision can eliminate every sufficiently large tree until
    the tested arithmetic prefix has already reached the halting guard. -/
theorem arbitrarily_large_false_trees_iff_safe (k : ℕ) :
    (∀ bound : ℕ, ∃ t : TernaryTree, bound < t.preorder.length ∧
      2^k ∣ numerator t.preorder.reverse ∧ ¬2^(k+2) ∣ numerator t.preorder.reverse) ↔
    ¬haltedBy k 8 := by
  constructor
  · intro candidates
    obtain ⟨t,hlarge,pass,_⟩ := candidates k
    exact ((fixed_modulus_spectrum hlarge).mp ⟨t,rfl,pass⟩).1
  · intro h bound
    obtain ⟨t,hlen,pass,fail⟩ := false_trees_two_extra_bits k bound h
    exact ⟨t,by omega,pass,fail⟩

/-- A concrete seed-8 consequence. At sizes `106+3*j` there are at least `3^j`
    different trees that pass 64 bits and are disproved by 66 bits. -/
theorem false_trees_at_64 (j : ℕ) :
    ∃ f : (Fin j → Fin 3) → TernaryTree, Function.Injective f ∧ ∀ s,
      (f s).preorder.length=106+3*j ∧
      2^64 ∣ numerator (f s).preorder.reverse ∧ ¬2^66 ∣ numerator (f s).preorder.reverse := by
  have base : ¬haltedBy 99 8 := by simpa using seed64_safe 0
  have safe : ¬haltedBy 64 8 := by rintro ⟨t,ht,h⟩; exact base ⟨t,by omega,h⟩
  have count : evens 64=33 := by decide
  simpa [count] using exponentially_many_false_trees 64 j safe

#print axioms exponentially_many_false_trees
#print axioms arbitrarily_large_false_trees_iff_safe
#print axioms false_trees_at_64
end Antihydra
