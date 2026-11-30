import proofs.Antihydra.Counts
import proofs.Antihydra.AcceleratedDouble

namespace Antihydra.AcceleratedTerminalForest

open Finset Counting AcceleratedDouble
open private forest_mem forest_nodup slots_spec budget from proofs.Antihydra.Counts
open private shift_step from proofs.Antihydra.Proof

/-- The ordinary parity trace in chronological order. -/
def block (s : ℕ) : ℕ → List Bool
  | 0 => []
  | m+1 => (height s 8%2==0)::block (s+1) m

/-- The weighted numerator of the chronological digits, with starting ordinate zero. -/
def payload : List Bool → ℕ
  | [] => 0
  | b::w => 3^w.length*b.toNat+2*payload w

@[simp] theorem block_length (s m : ℕ) : (block s m).length=m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [block,ih]

private theorem increment (s : ℕ) : evens (s+1)=evens s+(height s 8%2==0).toNat := by
  by_cases h : height s 8%2=0 <;> simp [evens,h]

theorem block_count (s m : ℕ) : evens (s+m)=evens s+(block s m).count true := by
  induction m generalizing s with
  | zero => simp [block]
  | succ m ih =>
    rw [show s+(m+1)=s+1+m by omega,ih,increment,block,List.count_cons]
    cases (height s 8%2==0) <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem block_take {s i m : ℕ} (hi : i≤m) : (block s m).take i=block s i := by
  induction i generalizing s m with
  | zero => simp [block]
  | succ i ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp only [block,List.take_succ_cons]
    rw [ih (by omega)]

theorem payload_bound (w : List Bool) : payload w < 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [payload,List.length_cons,pow_succ]
    cases b <;> simp <;> omega

theorem payload_unique {v w : List Bool} (len : v.length=w.length) (eq : payload v=payload w) : v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      have l : v.length=w.length := by simpa using len
      simp only [payload,l] at eq
      have odd : (3:ℕ)^w.length%2=1 := by simp [Nat.pow_mod]
      have same : a=b := by
        by_contra bad
        cases a <;> cases b
        all_goals try exact bad rfl
        all_goals simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.zero_add] at eq
        all_goals omega
      subst b
      exact congrArg (List.cons a) (ih l (by omega))

theorem endpoint (s m : ℕ) :
    2^m*shifted (s+m)=3^m*shifted s+payload (block s m) := by
  induction m generalizing s with
  | zero => simp [block,payload]
  | succ m ih =>
    have h := ih (s+1)
    have step := shift_step s
    change 2*shifted (s+1)=3*shifted s+(height s 8%2==0).toNat at step
    rw [show s+(m+1)=s+1+m by omega,block,payload,block_length,pow_succ,pow_succ]
    calc 2^m*2*shifted (s+1+m)=2*(2^m*shifted (s+1+m)) := by ring
         _ = _ := by rw [h]; nlinarith only [congrArg (fun x => 3^m*x) step]

def classes (m j : ℕ) := ((forestWords m (m-3*j)).toFinset).image payload
def allClasses (m : ℕ) := (range ((m-1)/3+1)).biUnion (classes m)
def endpointClass (m z : ℕ) := (2^m*z)%3^m

/-- Exact count of triadic suffix classes for j even heights in m rounds,
    with every nonempty suffix having strictly negative credit. -/
theorem class_count (m j : ℕ) (hj : 3*j<m) :
    (m:ℤ)*(classes m j).card = (↑(m-3*j):ℤ)*Nat.choose m j := by
  let s := m-3*j
  have shape : 3*j+s=m := by dsimp [s]; omega
  have inj : Set.InjOn payload ↑(forestWords m s).toFinset := by
    intro v hv w hw eq
    have a := (forest_mem m s).mp (List.mem_toFinset.mp hv)
    have b := (forest_mem m s).mp (List.mem_toFinset.mp hw)
    exact payload_unique (a.1.trans b.1.symm) eq
  change (m:ℤ)*(((forestWords m s).toFinset.image payload).card:ℤ)=_
  rw [card_image_of_injOn inj,List.toFinset_card_of_nodup (forest_nodup _ _)]
  have card := forest_length s j
  have product := raney_product s j
  rw [shape] at card product
  rw [card]; exact product

def First (N : ℕ) : Prop := 3*evens N<N ∧ ∀ t<N, t≤3*evens t

theorem first_exact {N : ℕ} (h : First N) : 3*evens N+1=N := by
  obtain ⟨b,hs⟩ := h
  cases N with
  | zero => omega
  | succ n =>
    have a := hs n (by omega)
    have grow : evens n≤evens (n+1) := by rw [increment]; omega
    omega

/-- All suffix lengths of the same first-failure endpoint pass their
    corresponding ternary residue tests. -/
theorem at_first {s m : ℕ} (hm : 0<m) (h : First (s+m)) :
    ∃ j, 3*j<m ∧ evens (s+m)=evens s+j ∧
      endpointClass m (shifted (s+m)) ∈ classes m j := by
  let w := block s m
  let j := w.count true
  have cnt : evens (s+m)=evens s+j := block_count s m
  have exact := first_exact h
  have safe := h.2 s (by omega)
  have hj : 3*j<m := by omega
  let a := m-3*j
  have budgetW : budget a w := by
    constructor
    · change (block s m).length=3*j+(m-3*j)
      rw [block_length]; omega
    · intro i hi
      have lt : i<m := by simpa only [w,block_length] using hi
      have earlier := h.2 (s+i) (by omega)
      have cc := block_count s i
      rw [show w.take i=block s i from block_take lt.le]
      dsimp [a]; omega
  have forest : w∈forestWords m a := (forest_mem _ _).mpr ⟨block_length _ _,(slots_spec _ _).mpr budgetW⟩
  have affine := endpoint s m
  have bound : payload w<3^m := by simpa only [w,block_length] using payload_bound w
  refine ⟨j,hj,cnt,mem_image.mpr ⟨w,List.mem_toFinset.mpr forest,?_⟩⟩
  unfold endpointClass
  rw [affine,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt bound]

theorem all_at_first {N m : ℕ} (h : First N) (hm : 0<m) (within : m≤N) :
    endpointClass m (shifted N) ∈ allClasses m := by
  have eq : N-m+m=N := by omega
  obtain ⟨j,hj,_,res⟩ := at_first (s:=N-m) hm (eq.symm ▸ h)
  rw [eq] at res
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),res⟩

set_option maxRecDepth 10000 in
/-- The unscaled terminal shifted height can occupy only four of the
    729 residues modulo 3^6 at a first failure. -/
theorem six_residues {N : ℕ} (h : First N) (hn : 6≤N) :
    shifted N%729=0 ∨ shifted N%729=162 ∨ shifted N%729=243 ∨ shifted N%729=594 := by
  have got := all_at_first h (by decide : 0<6) hn
  change (64*shifted N)%729∈allClasses 6 at got
  have table : ∀ r : Fin 729, (64*r.val)%729∈allClasses 6 →
      r.val=0 ∨ r.val=162 ∨ r.val=243 ∨ r.val=594 := by decide
  apply table ⟨shifted N%729,Nat.mod_lt _ (by decide)⟩
  simpa [Nat.mul_mod] using got

private theorem payload_snoc (w : List Bool) (b : Bool) :
    payload (w++[b])=3*payload w+2^w.length*b.toNat := by
  induction w with
  | nil => simp [payload]
  | cons c w ih =>
    simp only [List.cons_append,payload,List.length_append,List.length_singleton,List.length_cons,List.length_nil,ih,pow_succ,pow_zero]
    ring

private theorem numerator_payload (w : List Bool) :
    numerator w = 3^w.length*7+payload w.reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [numerator,ih,List.reverse_cons,payload_snoc,List.length_reverse,List.length_cons,pow_succ]
    ring

private theorem block_snoc (s m : ℕ) : block s (m+1)=block s m++[height (s+m) 8%2==0] := by
  induction m generalizing s with
  | zero => simp [block]
  | succ m ih =>
    rw [block,ih (s+1)]
    simp [block,show s+1+m=s+(m+1) by omega]

private theorem seed_trace (m : ℕ) : block 0 m=(bits m).reverse := by
  induction m with
  | zero => rfl
  | succ m ih => rw [block_snoc,ih,bits,List.reverse_cons,Nat.zero_add]

def treeClasses (N : ℕ) := (forestWords N 1).toFinset.image payload

/-- A candidate in the actual seed interval and full ternary-tree
    residue set is exactly the first failing trace, with no false positives. -/
theorem first_iff_terminal (N : ℕ) :
    First N ↔ ∃ z : ℕ, 2^N*z/3^N=7 ∧ endpointClass N z ∈ treeClasses N := by
  constructor
  · intro h
    have pos : 0<N := by have := h.1; omega
    obtain ⟨j,hj,cnt,mem⟩ := at_first (s:=0) pos (by simpa only [Nat.zero_add] using h)
    simp only [Nat.zero_add,show evens 0=0 from rfl] at cnt mem
    have f := first_exact h
    have shape : N-3*j=1 := by omega
    refine ⟨shifted N,?_,?_⟩
    · have aff := endpoint 0 N
      simp only [Nat.zero_add,show shifted 0=7 from rfl] at aff
      have bound : payload (block 0 N)<3^N := by simpa only [block_length] using payload_bound (block 0 N)
      rw [aff,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt bound]
    · simpa only [classes,treeClasses,shape] using mem
  · rintro ⟨z,quot,good⟩
    obtain ⟨w,hw,code⟩ := mem_image.mp good
    have forest := (forest_mem N 1).mp (List.mem_toFinset.mp hw)
    have budgetW := (slots_spec 1 w).mp forest.2
    have split := Nat.mod_add_div (2^N*z) (3^N)
    change payload w=2^N*z%3^N at code
    rw [quot,←code] at split
    have full := numerator_payload w.reverse
    simp only [List.reverse_reverse,List.length_reverse,forest.1] at full
    have div : 2^w.reverse.length∣numerator w.reverse := by
      rw [List.length_reverse,forest.1,full]
      exact ⟨z,by omega⟩
    have raw := (valid_iff_seed_word w.reverse).mp div
    rw [List.length_reverse,forest.1] at raw
    have actual : w=block 0 N := by rw [seed_trace,←raw,List.reverse_reverse]
    rw [actual] at budgetW
    have cnt := block_count 0 N
    simp only [Nat.zero_add,show evens 0=0 from rfl] at cnt
    obtain ⟨total,earlier⟩ := budgetW
    rw [block_length] at total
    refine ⟨by omega,?_⟩
    intro t ht
    have pre := earlier t (by simpa only [block_length] using ht)
    rw [block_take ht.le] at pre
    have count := block_count 0 t
    simp only [Nat.zero_add,show evens 0=0 from rfl] at count
    omega

private theorem zero_forest (m : ℕ) : List.replicate m false∈forestWords m m := by
  induction m with
  | zero => simp [forestWords]
  | succ m ih =>
    simp only [forestWords,List.mem_append,List.replicate_succ]
    exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)

private theorem zero_value (m : ℕ) : payload (List.replicate m false)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,payload,ih]

theorem zero_allowed (m z : ℕ) (multiple : 3^m∣z) : endpointClass m z∈allClasses m := by
  have h : endpointClass m z=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right multiple _)
  rw [h]
  apply mem_biUnion.mpr
  refine ⟨0,mem_range.mpr (by omega),mem_image.mpr ⟨List.replicate m false,?_,zero_value m⟩⟩
  simpa only [Nat.mul_zero,Nat.sub_zero,List.mem_toFinset] using zero_forest m

/-- If a translated anchor band is at least one 3^m-spacing wide, a
    numerical endpoint with an all-zero m-step suffix survives every
    terminal test at that precision, for any anchor height. -/
theorem interval_has_zero_suffix (L m u : ℕ) (wide : 2^L*3^m≤3^L) :
    ∃ z : ℕ, 2^L*z/3^L=u ∧ 3^m∣z ∧ endpointClass m z∈allClasses m := by
  let A := 2^L*3^m
  let P := u*3^L
  let k := (P+A-1)/A
  have ap : 0<A := by dsimp [A]; positivity
  have rem := Nat.mod_lt (P+A-1) ap
  have di := Nat.mod_add_div (P+A-1) A
  change (P+A-1)%A+A*k=P+A-1 at di
  have lo : P≤A*k := by omega
  have hi : A*k<P+A := by omega
  let z := 3^m*k
  have prod : 2^L*z=A*k := by dsimp [z,A]; ring
  have div : 3^m∣z := ⟨k,rfl⟩
  refine ⟨z,?_,div,zero_allowed m z div⟩
  rw [prod]
  apply Nat.div_eq_of_lt_le
  · exact lo
  · change A*k<(u+1)*3^L
    rw [Nat.add_mul,one_mul]
    exact hi.trans_le (Nat.add_le_add_left wide _)

theorem seven_nineteenths {L m : ℕ} (h : 19*m≤7*L) : 2^L*3^m≤3^L := by
  have base := Nat.pow_le_pow_left (by decide : 2^19≤3^12) L
  have powers : (2^L*3^m)^19≤(3^L)^19 := by
    rw [mul_pow,←pow_mul (2:ℕ),Nat.mul_comm L 19,pow_mul]
    calc (2^19)^L*(3^m)^19 ≤ (3^12)^L*(3^m)^19 := Nat.mul_le_mul_right _ base
         _ = 3^(12*L+m*19) := by rw [pow_add,pow_mul,pow_mul]
         _ ≤ 3^(L*19) := Nat.pow_le_pow_right (by decide) (by omega)
         _ = _ := pow_mul ..
  exact Nat.le_of_not_lt (fun bad => (Nat.not_lt_of_ge powers) (Nat.pow_lt_pow_left bad (by decide)))

theorem safe_sample : shifted 40%729=243 ∧ evens 40=20 := by decide

#print axioms interval_has_zero_suffix
#print axioms seven_nineteenths
#print axioms first_iff_terminal

#print axioms class_count
#print axioms at_first
#print axioms six_residues

end Antihydra.AcceleratedTerminalForest
