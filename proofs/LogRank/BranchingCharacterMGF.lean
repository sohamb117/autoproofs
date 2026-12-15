import proofs.LogRank.BranchingAnchorTable

/-! Products of arbitrarily many physical row signs in the branching
table obey the same exponential-moment bound as a single physical row.
A global leaf-sign flip annihilates odd products in expectation. At an
internal node one root bit gives zero response; on the other, the two
independent child responses have coefficients of absolute value at most one. -/

namespace LogRank.BranchingCharacterMGF

open BranchingAnchorTable Finset
noncomputable section

def character (n : ℕ) : List (Input n) → Input n → ℝ
  | [],_ => 1
  | a::as,y => table n a y*character n as y

def response (n : ℕ) (as : List (Input n)) (x : Input n) :=
  mean (fun y ↦ table n x y*character n as y)

private def moment (n : ℕ) (as : List (Input n)) := mean (character n as)

theorem character_eq_prod (n : ℕ) (as : List (Input n)) (y : Input n) :
    character n as y=(as.map (fun a ↦ table n a y)).prod := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [character,ih]

private theorem char_bound (n : ℕ) (as : List (Input n)) (y : Input n) :
    |character n as y|=1 := by
  induction as with
  | nil => simp [character]
  | cons a as ih => rcases signs n a y with h|h <;> simp [character,h,ih]

private theorem mean_mono {A : Type*} [Fintype A] {f g : A→ℝ} (h : ∀ x,f x≤g x) :
    mean f≤mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ ↦ h x)) (Nat.cast_nonneg _)

private theorem moment_bound (n : ℕ) (as : List (Input n)) : |moment n as|≤1 := by
  have each (y : Input n) := abs_le.mp (char_bound n as y).le
  apply abs_le.mpr
  exact ⟨(mean_const (A:=Input n) (-1)).symm.le.trans (mean_mono (fun x ↦ (each x).1)),
    (mean_mono (fun x ↦ (each x).2)).trans (mean_const (A:=Input n) 1).le⟩

private def flip : (n : ℕ) → Input n → Input n
  | 0,y => !y
  | n+1,y => (y.1,flip n y.2.1,flip n y.2.2)

private theorem flip_sign (n : ℕ) (a y : Input n) : table n a (flip n y) = -table n a y := by
  induction n with
  | zero => cases a <;> cases y <;> norm_num [flip,table,signBit]
  | succ n ih => simp only [flip,table]; split <;> apply ih

private theorem flip_mean (n : ℕ) (f : Input n→ℝ) : mean (fun y ↦ f (flip n y))=mean f := by
  induction n with
  | zero => simp only [mean_zero_input,flip,Bool.not_false,Bool.not_true,add_comm]
  | succ n ih =>
    rw [mean_node,mean_node n f]
    simp only [flip]
    have inner (b : Bool) (u : Input n) : mean (fun v ↦ f (b,flip n u,flip n v)) =
        mean (fun v ↦ f (b,flip n u,v)) := ih (fun v ↦ f (b,flip n u,v))
    have outer (b : Bool) : mean (fun u ↦ mean (fun v ↦ f (b,flip n u,v))) =
        mean (fun u ↦ mean (fun v ↦ f (b,u,v))) := ih (fun u ↦ mean (fun v ↦ f (b,u,v)))
    simp only [inner,outer]

private theorem moment_odd (n : ℕ) (as : List (Input n)) (odd : as.length%2=1) : moment n as=0 := by
  have flip_char (bs : List (Input n)) (y : Input n) :
      character n bs (flip n y)=(-1:ℝ)^bs.length*character n bs y := by
    induction bs with
    | nil => simp [character]
    | cons a bs ih => simp only [character,flip_sign,ih,List.length_cons,pow_succ]; ring
  have parity : Odd as.length := Nat.odd_iff.mpr odd
  have h := flip_mean n (character n as)
  simp_rw [flip_char,parity.neg_one_pow,mean_lmul] at h
  unfold moment; linarith

/-- A product of an even number of anchors has zero correlation with every row. -/
theorem response_even (n : ℕ) (as : List (Input n)) (even : as.length%2=0) (x : Input n) :
    response n as x=0 :=
  moment_odd n (x::as) (by simp only [List.length_cons]; omega)

private def pick {n : ℕ} (tag side : Bool) : List (Input (n+1)) → List (Input n)
  | [] => []
  | a::as => if a.1=tag then (if side then a.2.2 else a.2.1)::pick tag side as else pick tag side as

private theorem lengths {n : ℕ} (as : List (Input (n+1))) (u v : Bool) :
    (pick false u as).length+(pick true v as).length=as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h:a.1 <;> simp [pick,h] <;> omega

private theorem side_length {n : ℕ} (as : List (Input (n+1))) (t b : Bool) :
    (pick t b as).length=(pick t false as).length := by
  induction as with
  | nil => rfl
  | cons a as ih => by_cases h:a.1=t <;> simp [pick,h,ih]

private theorem split_character (n : ℕ) (as : List (Input (n+1))) (b : Bool) (u v : Input n) :
    character (n+1) as (b,u,v)=character n (pick b false as) u*character n (pick (!b) true as) v := by
  induction as with
  | nil => simp [character,pick]
  | cons a as ih =>
    rcases a with ⟨c,x,y⟩
    cases b <;> cases c <;> simp_all [character,pick,table,mul_assoc,mul_left_comm]

private theorem response_node (n : ℕ) (as : List (Input (n+1))) (b : Bool) (u v : Input n) :
    response (n+1) as (b,u,v) =
    (moment n (pick (!b) true as)*response n (pick b false as) u+
     moment n (pick (!b) false as)*response n (pick b true as) v)/2 := by
  have L (f g h : Input n→ℝ) :
      mean (fun x ↦ mean (fun y ↦ f x*(g x*h y)))=mean h*mean (fun x ↦ f x*g x) := by
    simp_rw [←mul_assoc,mean_lmul,mean_rmul]
    ring
  have R (f g h : Input n→ℝ) :
      mean (fun x ↦ mean (fun y ↦ f y*(g x*h y)))=mean g*mean (fun y ↦ f y*h y) := by
    simp_rw [mul_left_comm (f _) (g _),mean_lmul,mean_rmul]
  unfold response
  rw [mean_node]
  cases b <;> simp [table,split_character,moment,L,R,add_comm]

private theorem mgf_nonneg (n : ℕ) (t : ℝ) : 0≤mgf n t := by
  cases n with
  | zero => exact (Real.cosh_pos _).le
  | succ n => unfold mgf; positivity

private theorem mgf_le (n : ℕ) {s t : ℝ} (h : |s|≤|t|) : mgf n s≤mgf n t := by
  induction n with
  | zero => exact Real.cosh_le_cosh.mpr h
  | succ n ih => unfold mgf; nlinarith [mul_self_le_mul_self (mgf_nonneg n s) ih]

private theorem one_le_mgf (n : ℕ) (t : ℝ) : 1≤mgf n t := by
  have zero (m : ℕ) : mgf m 0=1 := by induction m with
    | zero => simp [mgf]
    | succ m ih => norm_num [mgf,ih]
  simpa only [zero] using mgf_le n (s:=0) (t:=t) (by simp)

private def observed (n : ℕ) (as : List (Input n)) (t : ℝ) :=
  mean (fun x ↦ Real.exp (t*(2:ℝ)^n*response n as x))

private theorem observed_nonneg (n : ℕ) (as : List (Input n)) (t : ℝ) : 0≤observed n as t := by
  exact (mean_const (A:=Input n) 0).symm.le.trans (mean_mono (fun _ ↦ (Real.exp_pos _).le))

private theorem zero_response (n : ℕ) (as : List (Input (n+1))) (b : Bool)
    (odd : (pick (!b) false as).length%2=1) (u v : Input n) :
    response (n+1) as (b,u,v)=0 := by
  have other : (pick (!b) true as).length%2=1 := by rwa [side_length as (!b) true]
  rw [response_node,moment_odd n _ odd,moment_odd n _ other]
  ring

private theorem observed_node (n : ℕ) (as : List (Input (n+1))) (t : ℝ) (b : Bool) :
    mean (fun u ↦ mean (fun v ↦ Real.exp (t*2^(n+1)*response (n+1) as (b,u,v)))) =
      observed n (pick b false as) (t*moment n (pick (!b) true as))*
      observed n (pick b true as) (t*moment n (pick (!b) false as)) := by
  have splitexp (c d z w : ℝ) : Real.exp (t*2^(n+1)*((c*z+d*w)/2)) =
      Real.exp ((t*c)*2^n*z)*Real.exp ((t*d)*2^n*w) := by
    rw [←Real.exp_add,pow_succ]; congr 1; ring
  simp_rw [response_node,splitexp,mean_lmul,mean_rmul]
  rfl

/-- The uniform exponential moment of the correlation with any product
of physical answers is no larger than that of one physical answer. -/
theorem character_mgf (n : ℕ) (as : List (Input n)) (t : ℝ) :
    mean (fun x ↦ Real.exp (t*(2:ℝ)^n*response n as x))≤mgf n t := by
  change observed n as t≤_
  induction n generalizing t with
  | zero =>
    let m := moment 0 (false::as)
    have base (x : Input 0) : response 0 as x=signBit x*m := by
      unfold response m moment
      simp only [character,table,signBit,Bool.false_eq_true,ite_false,one_mul,mul_assoc,mean_lmul]
    have eqn : observed 0 as t=Real.cosh (t*m) := by
      simp only [observed,mean_zero_input,base,signBit,pow_zero,ite_true,ite_false,
        Bool.false_eq_true,mul_one,one_mul,neg_one_mul,mul_neg,Real.cosh_eq]
    rw [eqn]
    change Real.cosh (t*m)≤Real.cosh t
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (moment_bound 0 (false::as)) (abs_nonneg t)).trans_eq (mul_one _)
  | succ n ih =>
    by_cases even : as.length%2=0
    · simpa [observed,response_even _ _ even] using one_le_mgf (n+1) t
    · let E (b : Bool) := mean (fun u ↦ mean (fun v ↦ Real.exp (t*2^(n+1)*response (n+1) as (b,u,v))))
      have zero (b : Bool) (odd : (pick (!b) false as).length%2=1) : E b=1 := by
        simp [E,zero_response _ _ b odd]
      have bound (bs cs : List (Input n)) : observed n bs (t*moment n cs)≤mgf n t := by
        apply (ih bs _).trans (mgf_le n ?_)
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (moment_bound n cs) (abs_nonneg t)).trans_eq (mul_one _)
      have estimate (b : Bool) : E b≤(mgf n t)^2 := by
        dsimp only [E]; rw [observed_node,pow_two]
        exact mul_le_mul (bound _ _) (bound _ _) (observed_nonneg ..) (mgf_nonneg n t)
      have pos : ∃ b : Bool,E b=1 := by
        by_cases hf:(pick false false as).length%2=1
        · exact ⟨true,zero true hf⟩
        · exact ⟨false,zero false (by
            change (pick true false as).length%2=1
            have := lengths as false false
            omega)⟩
      obtain ⟨b,hb⟩ := pos
      unfold observed
      rw [mean_node]
      change (E false+E true)/2≤(1+(mgf n t)^2)/2
      cases b <;> linarith [estimate true,estimate false]


end
end LogRank.BranchingCharacterMGF
