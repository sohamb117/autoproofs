import proofs.LogRank.ModuloThree

namespace LogRank.ModuloThree

def vadd : (n : ℕ) → FCoeff n → FCoeff n → FCoeff n
  | 0, _, _ => ()
  | n+1, (s,a), (t,b) => (s+t,vadd n a b)

def vsub : (n : ℕ) → FCoeff n → FCoeff n → FCoeff n
  | 0, _, _ => ()
  | n+1, (s,a), (t,b) => (s-t,vsub n a b)

theorem fv_add (n : ℕ) (a b : FCoeff n) (x : Cube n) :
    fv n (vadd n a b) x = fv n a x + fv n b x := by
  induction n with
  | zero => simp [fv]
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨t,b⟩ := b; obtain ⟨z,x⟩ := x
    cases z <;> simp [fv,vadd,ih,add_comm,add_assoc,add_left_comm]

theorem fv_sub (n : ℕ) (a b : FCoeff n) (x : Cube n) :
    fv n (vsub n a b) x = fv n a x - fv n b x := by
  induction n with
  | zero => simp [fv]
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨t,b⟩ := b; obtain ⟨z,x⟩ := x
    cases z <;> simp [fv,vsub,ih,sub_eq_add_neg,add_comm,add_assoc,add_left_comm]

def kernel (n : ℕ) (a : FCoeff n) (x : Cube n) := decide (fv n a x = 0)

def pairKernel (n : ℕ) (a b : FCoeff n) (x : Cube n) := kernel n a x && kernel n b x

/-- Nonvanishing of the four projective linear combinations characterizes
linear independence of two normals over the three-element field. -/
def IndependentPair (n : ℕ) (a b : FCoeff n) :=
  a ≠ fzero n ∧ b ≠ fzero n ∧ vadd n a b ≠ fzero n ∧ vsub n a b ≠ fzero n

private theorem projective_count (n : ℕ) (f g : Cube n → ZMod 3) :
    weight n (fun x => decide (f x = 0)) + weight n (fun x => decide (g x = 0)) +
    weight n (fun x => decide (f x + g x = 0)) + weight n (fun x => decide (f x-g x = 0)) =
    2^n + 3 * weight n (fun x => decide (f x = 0) && decide (g x = 0)) := by
  induction n with
  | zero =>
    simp only [weight]
    have localCount (a b : ZMod 3) :
        (decide (a=0)).toNat + (decide (b=0)).toNat +
        (decide (a+b=0)).toNat + (decide (a-b=0)).toNat =
        2^0+3*(decide (a=0) && decide (b=0)).toNat := by
      fin_cases a <;> fin_cases b <;> decide
    exact localCount _ _
  | succ n ih =>
    have lo := ih (fun x => f (false,x)) (fun x => g (false,x))
    have hi := ih (fun x => f (true,x)) (fun x => g (true,x))
    simp only [weight,Nat.pow_succ] at *; omega

private theorem one_check_bound (n : ℕ) (R : Cube n → Bool) (A : FCoeff n)
    (realSpan : FullReal n R)
    (ann : ∀x, R x=true → fv n A x=0) (nz : A≠fzero n) :
    32*weight n (kernel n A) ≤ 11*2^n := by
  have hs : FullReal n (kernel n A) := by
    intro V hv; apply realSpan
    intro x hx; apply hv; simp [kernel,ann x hx]
  by_contra! h
  have impossible := rank_mod_three n (kernel n A) h hs A (by
    intro x hx; simpa [kernel] using hx)
  exact nz impossible

/-- A full-real-span binary row set with two independent ternary
annihilating relations has density at most one eighth. -/
theorem corank_two_bound (n : ℕ) (R : Cube n → Bool) (a b : FCoeff n)
    (hs : FullReal n R) (hi : IndependentPair n a b)
    (ha : ∀x, R x=true → fv n a x=0) (hb : ∀x, R x=true → fv n b x=0) :
    8 * weight n R ≤ 2^n := by
  obtain ⟨ia,ib,ip,im⟩ := hi
  have ba := one_check_bound n R a hs ha ia
  have bb := one_check_bound n R b hs hb ib
  have bp := one_check_bound n R (vadd n a b) hs
    (fun x hx => by simp [fv_add,ha x hx,hb x hx]) ip
  have bm := one_check_bound n R (vsub n a b) hs
    (fun x hx => by simp [fv_sub,ha x hx,hb x hx]) im
  have total : weight n (kernel n a) + weight n (kernel n b) + weight n (kernel n (vadd n a b)) +
      weight n (kernel n (vsub n a b)) = 2^n + 3*weight n (pairKernel n a b) := by
    change weight n (fun x => decide (fv n a x = 0)) + weight n (fun x => decide (fv n b x = 0)) +
      weight n (fun x => decide (fv n (vadd n a b) x = 0)) +
      weight n (fun x => decide (fv n (vsub n a b) x = 0)) =
      2^n + 3*weight n (fun x => decide (fv n a x = 0) && decide (fv n b x = 0))
    simpa only [fv_add,fv_sub] using projective_count n (fv n a) (fv n b)
  have subset := weight_mono n R (pairKernel n a b) (fun x hx => by
    simp [pairKernel,kernel,ha x hx,hb x hx])
  omega

def first7 : FCoeff 7 := (1,0,0,1,1,2,2,())
def second7 : FCoeff 7 := (0,1,1,1,1,1,1,())
def witnessRows := pairKernel 7 first7 second7

theorem witness_card : weight 7 witnessRows = 16 := by decide

theorem witness_independent : IndependentPair 7 first7 second7 := by
  unfold IndependentPair
  change ((1,0,0,1,1,2,2,()): FCoeff 7) ≠ fzero 7 ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · intro h; exact (by decide : (1:ZMod 3) ≠ 0) (congrArg Prod.fst h)
  · intro h; exact (by decide : (1:ZMod 3) ≠ 0) (congrArg (fun p => p.2.1) h)
  · intro h; exact (by decide : (1:ZMod 3) ≠ 0) (congrArg Prod.fst h)
  · intro h; exact (by decide : (1:ZMod 3) ≠ 0) (congrArg Prod.fst h)

theorem witness_annihilation (x : Cube 7) (hx : witnessRows x=true) :
    fv 7 first7 x = 0 ∧ fv 7 second7 x = 0 := by
  simpa [witnessRows,pairKernel,kernel] using hx

theorem witness_real : FullReal 7 witnessRows := by
  rintro ⟨a,b,c,d,e,f,g,⟨⟩⟩ h
  have h1 := h (false,false,true,false,true,false,true,()) (by decide)
  have h2 := h (false,false,true,false,true,true,false,()) (by decide)
  have h3 := h (false,false,true,true,false,false,true,()) (by decide)
  have h4 := h (false,true,false,false,true,false,true,()) (by decide)
  have h5 := h (true,false,false,false,true,true,true,()) (by decide)
  have h6 := h (true,false,true,true,true,false,false,()) (by decide)
  have h7 := h (true,true,true,false,false,false,true,()) (by decide)
  simp [realValue] at h1 h2 h3 h4 h5 h6 h7
  have aa : a=0 := by linarith
  have bb : b=0 := by linarith
  have cc : c=0 := by linarith
  have dd : d=0 := by linarith
  have ee : e=0 := by linarith
  have ff : f=0 := by linarith
  have gg : g=0 := by linarith
  simp [zeros,aa,bb,cc,dd,ee,ff,gg]

def supp : (n : ℕ) → FCoeff n → ℕ
  | 0, _ => 0
  | n+1, (s,a) => supp n a + if s = 0 then 0 else 1

def pairSupp : (n : ℕ) → FCoeff n → FCoeff n → ℕ
  | 0,_,_ => 0
  | n+1,(s,a),(t,b) => pairSupp n a b + if s=0 ∧ t=0 then 0 else 1

private theorem signed_supp (n : ℕ) (s : Coeff n) :
    supp n (lift3 n s) = positive n s + negative n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v,s⟩ := s
    cases v <;> simp [supp,positive,negative,lift3,Sign.val,ih] <;> omega

private theorem supp_sum (n : ℕ) (a b : FCoeff n) :
    supp n a + supp n b + supp n (vadd n a b) + supp n (vsub n a b) = 3*pairSupp n a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨t,b⟩ := b
    have localCount : (if s=0 then 0 else 1:ℕ) + (if t=0 then 0 else 1) +
        (if s+t=0 then 0 else 1) + (if s-t=0 then 0 else 1) =
        3*(if s=0 ∧ t=0 then 0 else 1) := by
      fin_cases s <;> fin_cases t <;> decide
    have h := ih a b
    simp only [supp,pairSupp,vadd,vsub]; omega

private theorem single_stable (n : ℕ) (R : Cube n → Bool) (A : FCoeff n)
    (realSpan : FullReal n R) (ann : ∀x, R x=true → fv n A x=0) (nz : A≠fzero n)
    (density : 43*2^n < 128*weight n (kernel n A)) :
    (supp n A = 5 ∨ supp n A = 6) ∧ 32*weight n (kernel n A) = 11*2^n := by
  obtain ⟨s,rfl⟩ := lift3_surj n A
  have eq : kernel n (lift3 n s) = modular n s 0 := by
    funext x
    simp only [kernel,modular,lift3_value,ZMod.intCast_zmod_eq_zero_iff_dvd,zero_sub]
    congr 1
    exact propext ⟨fun h => by have := Int.emod_eq_zero_of_dvd h; omega,
      fun h => by apply Int.dvd_of_emod_eq_zero; omega⟩
  have no_lift : ∃x, kernel n (lift3 n s) x=true ∧ value n s x ≠ 0 := by
    by_contra! all_lift
    apply nz; apply zero_transfer
    apply realSpan
    intro x hx; rw [lift_value,all_lift x (by simp [kernel,ann x hx])]; simp
  obtain ⟨hc,hm⟩ := stability n _ s density (fun x hx => eq ▸ hx) no_lift
  rw [signed_supp,eq]
  exact ⟨hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),hm⟩

/-- Above 47/384 density, every full-real-span subset of such a common
kernel sits in a kernel of extremal density one eighth. That kernel
depends on only seven or eight coordinates. -/
theorem corank_two_stability (n : ℕ) (R : Cube n → Bool) (a b : FCoeff n)
    (hs : FullReal n R) (hi : IndependentPair n a b)
    (ha : ∀x, R x=true → fv n a x=0) (hb : ∀x, R x=true → fv n b x=0)
    (hd : 47*2^n < 384*weight n R) :
    8*weight n (pairKernel n a b) = 2^n ∧ (pairSupp n a b = 7 ∨ pairSupp n a b = 8) := by
  obtain ⟨ia,ib,ip,im⟩ := hi
  have hap x (hx : R x=true) : fv n (vadd n a b) x=0 := by simp [fv_add,ha x hx,hb x hx]
  have ham x (hx : R x=true) : fv n (vsub n a b) x=0 := by simp [fv_sub,ha x hx,hb x hx]
  have ba := one_check_bound n R a hs ha ia
  have bb := one_check_bound n R b hs hb ib
  have bp := one_check_bound n R (vadd n a b) hs hap ip
  have bm := one_check_bound n R (vsub n a b) hs ham im
  have total : weight n (kernel n a) + weight n (kernel n b) + weight n (kernel n (vadd n a b)) +
      weight n (kernel n (vsub n a b)) = 2^n + 3*weight n (pairKernel n a b) := by
    change weight n (fun x => decide (fv n a x = 0)) + weight n (fun x => decide (fv n b x = 0)) +
      weight n (fun x => decide (fv n (vadd n a b) x = 0)) +
      weight n (fun x => decide (fv n (vsub n a b) x = 0)) =
      2^n + 3*weight n (fun x => decide (fv n a x = 0) && decide (fv n b x = 0))
    simpa only [fv_add,fv_sub] using projective_count n (fv n a) (fv n b)
  have subset := weight_mono n R (pairKernel n a b) (fun x hx => by
    simp [pairKernel,kernel,ha x hx,hb x hx])
  obtain ⟨sa,ea⟩ := single_stable n R a hs ha ia (by omega)
  obtain ⟨sb,eb⟩ := single_stable n R b hs hb ib (by omega)
  obtain ⟨sp,ep⟩ := single_stable n R (vadd n a b) hs hap ip (by omega)
  obtain ⟨sm,em⟩ := single_stable n R (vsub n a b) hs ham im (by omega)
  have ss := supp_sum n a b
  exact ⟨by omega,by omega⟩

private def shifted (n : ℕ) (a b : FCoeff n) (A B : ZMod 3) (x : Cube n) :=
  decide (fv n a x = A) && decide (fv n b x = B)

private theorem support_bounds (n : ℕ) (a b : FCoeff n) :
    pairSupp n a b ≤ n ∧ supp n a ≤ pairSupp n a b ∧ supp n b ≤ pairSupp n a b ∧
      supp n (vadd n a b) ≤ pairSupp n a b ∧ supp n (vsub n a b) ≤ pairSupp n a b := by
  induction n with
  | zero => simp [supp,pairSupp]
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨t,b⟩ := b
    obtain ⟨hl,ha,hb,hp,hm⟩ := ih a b
    have h₁ : (if s+t=0 then 0 else 1 : ℕ) ≤ 1 := by split <;> decide
    have h₂ : (if s-t=0 then 0 else 1 : ℕ) ≤ 1 := by split <;> decide
    by_cases hs : s = 0 <;> by_cases ht : t=0 <;> simp [supp,pairSupp,vadd,vsub,hs,ht] <;> omega

private theorem shifted_multiple (n : ℕ) (a b : FCoeff n) (A B : ZMod 3) :
    ∃ k, weight n (shifted n a b A B) = 2^(n-pairSupp n a b) * k := by
  induction n generalizing A B with
  | zero => exact ⟨weight 0 (shifted 0 a b A B), by simp [pairSupp]⟩
  | succ n ih =>
    obtain ⟨s,a⟩ := a; obtain ⟨t,b⟩ := b
    have count : weight (n+1) (shifted (n+1) (s,a) (t,b) A B) =
        weight n (shifted n a b A B) + weight n (shifted n a b (A-s) (B-t)) := by
      have alg (i j k : ZMod 3) : (i+j=k) ↔ i=k-j := eq_sub_iff_add_eq.symm
      simp [weight,shifted,fv,alg]; rfl
    rw [count]
    have supportLe := (support_bounds n a b).1
    obtain ⟨i,hi⟩ := ih a b A B
    by_cases h : s=0 ∧ t=0
    · obtain ⟨rfl,rfl⟩ := h; refine ⟨i,?_⟩
      have e : n+1 - pairSupp n a b = (n-pairSupp n a b)+1 := by omega
      simp [pairSupp,e,Nat.pow_succ,hi,Nat.mul_assoc,Nat.two_mul,Nat.mul_add]
    · obtain ⟨j,hj⟩ := ih a b (A-s) (B-t)
      exact ⟨i+j,by simp [hi,hj,pairSupp,h,Nat.mul_add]⟩

private theorem nine_grid (n : ℕ) (a b : FCoeff n) (hu : pairSupp n a b ≤ 9) :
    ∃t, 512 * weight n (pairKernel n a b) = t * 2^n := by
  let u := pairSupp n a b
  have un := (support_bounds n a b).1
  obtain ⟨k,hk⟩ := shifted_multiple n a b 0 0
  change weight n (pairKernel n a b) = 2^(n-u)*k at hk
  have p9 : (512:ℕ) = 2^(9-u) * 2^u := by
    rw [←Nat.pow_add,Nat.sub_add_cancel hu]
  have pn : (2:ℕ)^n = 2^(n-u) * 2^u := by rw [←Nat.pow_add,Nat.sub_add_cancel un]
  exact ⟨2^(9-u)*k, by rw [hk,p9,pn]; ac_rfl⟩

/-- The second-largest density is exactly 31/256: above it an admissible
kernel must reach 1/8, and is supported on only seven or eight coordinates. -/
theorem corank_two_gap (n : ℕ) (R : Cube n → Bool) (a b : FCoeff n)
    (hs : FullReal n R) (hi : IndependentPair n a b)
    (ha : ∀x, R x=true → fv n a x=0) (hb : ∀x, R x=true → fv n b x=0)
    (hd : 31*2^n < 256*weight n R) :
    8*weight n (pairKernel n a b) = 2^n ∧ (pairSupp n a b = 7 ∨ pairSupp n a b = 8) := by
  obtain ⟨ia,ib,ip,im⟩ := hi
  have hap x (hx : R x=true) : fv n (vadd n a b) x=0 := by simp [fv_add,ha x hx,hb x hx]
  have ham x (hx : R x=true) : fv n (vsub n a b) x=0 := by simp [fv_sub,ha x hx,hb x hx]
  have ba := one_check_bound n R a hs ha ia
  have bb := one_check_bound n R b hs hb ib
  have bp := one_check_bound n R (vadd n a b) hs hap ip
  have bm := one_check_bound n R (vsub n a b) hs ham im
  have total : weight n (kernel n a) + weight n (kernel n b) + weight n (kernel n (vadd n a b)) +
      weight n (kernel n (vsub n a b)) = 2^n + 3*weight n (pairKernel n a b) := by
    change weight n (fun x => decide (fv n a x = 0)) + weight n (fun x => decide (fv n b x = 0)) +
      weight n (fun x => decide (fv n (vadd n a b) x = 0)) +
      weight n (fun x => decide (fv n (vsub n a b) x = 0)) =
      2^n + 3*weight n (fun x => decide (fv n a x = 0) && decide (fv n b x = 0))
    simpa only [fv_add,fv_sub] using projective_count n (fv n a) (fv n b)
  have inclusion (x) (hx : R x=true) : pairKernel n a b x = true := by
    simp [pairKernel,kernel,ha x hx,hb x hx]
  have subset := weight_mono n R (pairKernel n a b) inclusion
  have small (v : FCoeff n) (ann : ∀x, R x=true → fv n v x=0) (nonzero : v≠fzero n) :
      128*weight n (kernel n v) ≤ 43*2^n ∨ supp n v ≤ 6 := by
    by_cases hg : 43*2^n < 128*weight n (kernel n v)
    · have sv := (single_stable n R v hs ann nonzero hg).1; omega
    · omega
  have S := supp_sum n a b
  obtain ⟨_,A,B,P,M⟩ := support_bounds n a b
  have nine : pairSupp n a b ≤ 9 := by
    rcases small a ha ia with x|x <;> rcases small b hb ib with y|y <;>
      rcases small (vadd n a b) hap ip with z|z <;>
      rcases small (vsub n a b) ham im with w|w <;> omega
  obtain ⟨t,he⟩ := nine_grid n a b nine
  have mulBound : 62*2^n < t*2^n := by omega
  have tl : 62<t := Nat.lt_of_mul_lt_mul_right mulBound
  have mult := Nat.mul_le_mul_right (2^n) tl
  have positive : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  have larger : 47*2^n < 384*weight n (pairKernel n a b) := by omega
  have full : FullReal n (pairKernel n a b) := fun v hv => hs v (fun x hx => hv x (inclusion x hx))
  apply corank_two_stability n _ a b full ⟨ia,ib,ip,im⟩ _ _ larger
  · intro x hx; exact (show fv n a x=0 ∧ fv n b x=0 by simpa [pairKernel,kernel] using hx).1
  · intro x hx; exact (show fv n a x=0 ∧ fv n b x=0 by simpa [pairKernel,kernel] using hx).2

def first9 : FCoeff 9 := (0,0,0,1,1,1,1,1,1,())
def second9 : FCoeff 9 := (1,1,1,1,1,1,2,2,2,())
def gapRows := pairKernel 9 first9 second9

theorem gap_card : weight 9 gapRows = 62 := by decide

theorem gap_independent : IndependentPair 9 first9 second9 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h; exact (by decide : (1:ZMod 3) ≠ 0) (congrArg (fun p => p.2.2.2.1) h)
  · intro h; exact (by decide : (1:ZMod 3) ≠ 0) (congrArg Prod.fst h)
  · intro h; exact (by decide : (1:ZMod 3) ≠ 0) (congrArg Prod.fst h)
  · intro h; exact (by decide : (2:ZMod 3) ≠ 0) (congrArg Prod.fst h)

theorem gap_real : FullReal 9 gapRows := by
  rintro ⟨a,b,c,d,e,f,g,h,i,⟨⟩⟩ H
  have h1 := H (false,false,false,false,false,false,true,true,true,()) (by decide)
  have h2 := H (false,false,false,true,true,true,false,false,false,()) (by decide)
  have h3 := H (false,false,true,false,false,true,false,true,true,()) (by decide)
  have h4 := H (false,false,true,false,false,true,true,false,true,()) (by decide)
  have h5 := H (false,false,true,false,false,true,true,true,false,()) (by decide)
  have h6 := H (false,false,true,false,true,false,false,true,true,()) (by decide)
  have h7 := H (false,false,true,true,false,false,false,true,true,()) (by decide)
  have h8 := H (false,true,false,false,false,true,false,true,true,()) (by decide)
  have h9 := H (true,false,false,false,false,true,false,true,true,()) (by decide)
  simp [realValue] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have aa : a=0 := by linarith
  have bb : b=0 := by linarith
  have cc : c=0 := by linarith
  have dd : d=0 := by linarith
  have ee : e=0 := by linarith
  have ff : f=0 := by linarith
  have gg : g=0 := by linarith
  have hh : h=0 := by linarith
  have ii : i=0 := by linarith
  simp [zeros,aa,bb,cc,dd,ee,ff,gg,hh,ii]

#print axioms corank_two_gap
#print axioms gap_card
#print axioms gap_real
#print axioms gap_independent
#print axioms corank_two_stability
#print axioms corank_two_bound
#print axioms witness_card
#print axioms witness_independent
#print axioms witness_annihilation
#print axioms witness_real
end LogRank.ModuloThree
