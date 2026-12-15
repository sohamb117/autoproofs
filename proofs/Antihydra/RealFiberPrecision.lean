import proofs.Antihydra.RealFiberSeed
import proofs.Antihydra.AcceleratedNeighborUnique

namespace Antihydra.RealFiberPrecision

open AcceleratedTerminalForest RealFiberCover RealFiberStream MahlerOrbit
open private even_scale from proofs.Antihydra.AcceleratedNeighborUnique
open private height_floor from proofs.Antihydra.Proof
open private firstRounds from proofs.Antihydra.Modulus
open private numerator_payload seed_trace block_snoc from proofs.Antihydra.AcceleratedTerminalForest

set_option exponentiation.threshold 1024 in
private theorem power_cap {s j : ℕ} (cap : 2^j≤height s 8) : 200*j≤117*s+600 := by
  obtain ⟨_,upper⟩ := height_floor s
  have a : (2:ℕ)^(s+j)≤3^s*8 := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ cap).trans upper
  have b : (3:ℕ)^(s*200)≤2^(s*317) := by
    rw [Nat.mul_comm s 200,Nat.mul_comm s 317,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) s
  have d : (2:ℕ)^((s+j)*200)≤2^(s*317+600) := by
    calc
      _ ≤ (3^s*8)^200 := by simpa only [pow_mul] using Nat.pow_le_pow_left a 200
      _ = 3^(s*200)*8^200 := by rw [mul_pow,pow_mul]
      _ ≤ 2^(s*317)*8^200 := Nat.mul_le_mul_right _ b
      _ = _ := by rw [pow_add]; norm_num
  have expo := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp d
  omega

/-- The first odd height after position s is never further than this linear bound. -/
theorem next_odd (s : ℕ) :
    ∃ j : ℕ, 200*j≤117*s+600 ∧ p (s+j)=1 := by
  let existsOdd := (both_parities s).2
  let j := Nat.find existsOdd
  have occurs : p (s+j)=1 := Nat.find_spec existsOdd
  have evensBefore (i : ℕ) (early : i<j) : height (s+i) 8%2=0 := by
    have prior := Nat.find_min existsOdd early
    unfold p at prior
    omega
  have sc := even_scale s j evensBefore
  have cop : Nat.Coprime (2^j) (3^j) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have dvd := cop.dvd_of_dvd_mul_left (show 2^j∣3^j*height s 8 from ⟨_,sc.symm⟩)
  exact ⟨j,power_cap (Nat.le_of_dvd (by have := (height_floor s).1; omega) dvd),occurs⟩

private theorem transition (s : ℕ) :
    ∃ t, s≤t ∧ 200*(t+1)≤317*s+600 ∧ p t≠p (t+1) := by
  have occurs : ∃ j, p (s+j)≠p s := by
    obtain ⟨⟨a,e⟩,⟨b,o⟩⟩ := both_parities s
    by_cases z : p s=0
    · exact ⟨b,by omega⟩
    · exact ⟨a,by omega⟩
  let j := Nat.find occurs
  have changed : p (s+j)≠p s := Nat.find_spec occurs
  have before (i : ℕ) (early : i<j) : p (s+i)=p s := by
    by_contra bad
    exact Nat.find_min occurs early bad
  have hpos : 0<j := by
    by_contra! z
    simp [show j=0 by omega] at changed
  have cap : 2^j≤height s 8 := by
    obtain ⟨hl,_⟩ := height_floor s
    have cop : Nat.Coprime (2^j) (3^j) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    by_cases even : p s=0
    · have sc := even_scale s j (fun i hi => (before i hi).trans even)
      apply Nat.le_of_dvd (by omega : 0<height s 8)
      exact cop.dvd_of_dvd_mul_left ⟨_,sc.symm⟩
    · have odd : p s=1 := by unfold p at *; omega
      have sc := odd_block_scale s j (fun i hi => (before i hi).trans odd)
      have d : 2^j ∣ height s 8-1 := cop.dvd_of_dvd_mul_left ⟨_,sc.symm⟩
      have := Nat.le_of_dvd (by omega : 0<height s 8-1) d
      omega
  have bound := power_cap cap
  have prev := before (j-1) (by omega)
  refine ⟨s+(j-1),by omega,by omega,?_⟩
  rw [prev,show s+(j-1)+1=s+j by omega]
  exact Ne.symm changed

private theorem wrong_one {i : ℕ} (zero : p i=1) (big : 1/3<f i) :
    ∃ x : ℝ, 0<x ∧ x≤5/6 ∧ backward [true] x=f i := by
  have eq := digit_fract i
  rw [zero] at eq
  norm_num at eq
  have hi := (RealFiberStream.interior (i+1)).2
  let x := (3*f i-1)/2
  refine ⟨x,by dsimp [x]; linarith,by dsimp [x]; linarith,?_⟩
  norm_num [x,backward]
  ring

private theorem wrong_zero {i : ℕ} (small : f i≤5/9) :
    ∃ x : ℝ, 0<x ∧ x≤5/6 ∧ backward [false] x=f i := by
  have lo := (RealFiberStream.interior i).1
  let x := 3*f i/2
  refine ⟨x,by dsimp [x]; linarith,by dsimp [x]; linarith,?_⟩
  norm_num [x,backward]
  ring

/-- At every genuine parity change one of its two bits can be reversed,
    while keeping the resulting real residual in (0,5/6]. -/
private theorem wrong_at_change {t : ℕ} (changeBit : p t≠p (t+1)) :
    ∃ (B : ℕ) (b : Bool) (x : ℝ), (B=t ∨ B=t+1) ∧ b≠(height B 8%2==0) ∧
      0<x ∧ x≤5/6 ∧ backward [b] x=f B := by
  have eq := digit_fract t
  have bound (i : ℕ) : p i≤1 := by unfold p; omega
  have b0 := bound t
  have b1 := bound (t+1)
  by_cases e : p t=0
  · have o : p (t+1)=1 := by omega
    rw [e] at eq
    norm_num at eq
    by_cases big : 1/3<f (t+1)
    · obtain ⟨x,xp,xh,word⟩ := wrong_one o big
      exact ⟨t+1,true,x,Or.inr rfl,by change true≠(p (t+1)==0); simp [o],xp,xh,word⟩
    · obtain ⟨x,xp,xh,word⟩ := wrong_zero (show f t≤5/9 by linarith)
      exact ⟨t,false,x,Or.inl rfl,by change false≠(p t==0); simp [e],xp,xh,word⟩
  · have o : p t=1 := by omega
    have even : p (t+1)=0 := by omega
    rw [o] at eq
    norm_num at eq
    by_cases big : 1/3<f t
    · obtain ⟨x,xp,xh,word⟩ := wrong_one o big
      exact ⟨t,true,x,Or.inl rfl,by change true≠(p t==0); simp [o],xp,xh,word⟩
    · obtain ⟨x,xp,xh,word⟩ := wrong_zero (show f (t+1)≤5/9 by linarith)
      exact ⟨t+1,false,x,Or.inr rfl,by change false≠(p (t+1)==0); simp [even],xp,xh,word⟩

private theorem within_three {x : ℝ} (lo : 0<x) (hi : x≤5/6) :
    ∃ (a : List Bool) (y : ℝ), a.length≤3 ∧ 0<y ∧ y≤1/2 ∧ backward a y=x := by
  by_cases h0 : x≤1/2
  · exact ⟨[],x,by decide,lo,h0,rfl⟩
  by_cases h1 : x≤2/3
  · refine ⟨[true],(3*x-1)/2,by decide,by linarith,by linarith,?_⟩
    norm_num [backward]; ring
  by_cases h2 : x≤7/9
  · refine ⟨[true,true],(9*x-5)/4,by decide,by linarith,by linarith,?_⟩
    norm_num [backward]; ring
  · refine ⟨[true,true,true],(27*x-19)/8,by decide,by linarith,by linarith,?_⟩
    norm_num [backward]; ring

private theorem odd_enter {t : ℕ} (odd : p t=1) :
    ∃ (a : List Bool) (x : ℝ), a.length≤1 ∧ 0<x ∧ x≤1/2 ∧ backward a x=f t := by
  have rem := RealFiberStream.interior t
  have nxt := RealFiberStream.interior (t+1)
  have eq := digit_fract t
  rw [odd] at eq
  by_cases small : f t≤1/2
  · exact ⟨[],f t,by decide,rem.1,small,rfl⟩
  · let x := (3*f t-1)/2
    refine ⟨[true],x,by decide,by dsimp [x]; linarith,by dsimp [x]; norm_num at eq; linarith,?_⟩
    norm_num [x,backward]
    ring

/-- The transport congruence checks exactly the first s chronological digits. -/
theorem low_precision {w : List Bool} {s : ℕ} (room : s≤w.length) :
    2^s∣3^w.length*7+payload w ↔ w.take s=block 0 s := by
  have h := precision_iff_seed_prefix w.reverse s (by simpa using room)
  rw [numerator_payload,List.length_reverse,List.reverse_reverse] at h
  rw [h,firstRounds,List.length_reverse,←List.reverse_take,seed_trace]
  exact ⟨fun t => by simpa using congrArg List.reverse t,
         fun t => by simpa using congrArg List.reverse t⟩

private theorem sparse_tail {B N : ℕ} (a : List Bool) {x : ℝ}
    (xpos : 0<x) (xhalf : x≤1/2) (head : backward a x=f B)
    (room : 9*(B+a.length)+48<N) :
    ∃ (v : List Bool) (z : ℝ), let w := block 0 B++(a++v)
      w.length=N ∧ 0<z ∧ z<1 ∧ backward w z=f 0 ∧ 3*w.count true<N := by
  obtain ⟨words,res,hs⟩ := quarter_prefixes xpos xhalf
  let u := joinWords words N
  have h := hs N
  change N≤u.length ∧ 0<res N ∧ res N≤1/2 ∧ backward u (res N)=x ∧
    ∀ k≤u.length, 4*(u.take k).count true≤k+16 at h
  let k := N-B-a.length
  have klen : k≤u.length := by dsimp [k]; omega
  have cut : B+a.length+k=N := by dsimp [k]; omega
  let z := backward (u.drop k) (res N)
  have size : (block 0 B++(a++u.take k)).length=N := by
    simp [List.length_take,Nat.min_eq_left klen,←cut,Nat.add_assoc]
  have rng := backward_range (u.drop k) h.2.1 (by linarith only [h.2.2.1] : res N<1)
  have tail : backward (u.take k) z=x := by
    dsimp [z]; rw [←backward_append,List.take_append_drop,h.2.2.2.1]
  have bank := List.count_le_length (a:=true) (l:=block 0 B)
  rw [block_length] at bank
  have ab := List.count_le_length (a:=true) (l:=a)
  have bound := h.2.2.2.2 k klen
  refine ⟨u.take k,z,size,rng.1,rng.2,?_,?_⟩
  · rw [backward_append,backward_append,tail,head]
    simpa using RealFiberSeed.actual 0 B
  · simp only [List.count_append]; omega

private theorem initial {s B : ℕ} (hs : s≤B) (v : List Bool) :
    (block 0 B++v).take s=block 0 s := by
  rw [List.take_append_eq_append_take,block_length,Nat.sub_eq_zero_of_le hs,List.take_zero,List.append_nil]
  exact block_take hs

/-- At each sufficiently large prescribed endpoint the exact initial real
    residual and a linearly long genuine prefix jointly permit negative credit. -/
theorem prescribed (s N : ℕ) (large : 2853*s+16800<200*N) :
    ∃ (w : List Bool) (z : ℝ), w.length=N ∧ w.take s=block 0 s ∧
      2^s∣3^N*7+payload w ∧ 0<z ∧ z<1 ∧ backward w z=f 0 ∧ 3*w.count true<N := by
  obtain ⟨j,jb,odd⟩ := next_odd s
  obtain ⟨a,x,alen,xpos,xhalf,head⟩ := odd_enter odd
  obtain ⟨v,z,len,lo,hi,word,neg⟩ := sparse_tail a xpos xhalf head
    (N:=N) (by omega)
  have sameBits := initial (s:=s) (B:=s+j) (by omega) (a++v)
  refine ⟨_,z,len,sameBits,?_,lo,hi,word,neg⟩
  rw [←len]
  exact (low_precision (by rw [len]; omega)).mpr sameBits

/-- By using a nearby genuine parity change, the word with negative credit
    can be made provably distinct from the actual trace at this endpoint. -/
theorem prescribed_distinct (s N : ℕ) (large : 2853*s+22200<200*N) :
    ∃ (w : List Bool) (z : ℝ), w.length=N ∧ w.take s=block 0 s ∧ w≠block 0 N ∧
      2^s∣3^N*7+payload w ∧ 0<z ∧ z<1 ∧ backward w z=f 0 ∧ 3*w.count true<N := by
  obtain ⟨t,st,tb,changed⟩ := transition s
  obtain ⟨B,b,x,whereB,wrong,xlo,xhi,first⟩ := wrong_at_change changed
  have before : s≤B := by rcases whereB with h|h <;> omega
  have upper : 200*B≤317*s+600 := by rcases whereB with h|h <;> omega
  obtain ⟨a,y,alen,ylo,yhi,rest⟩ := within_three xlo xhi
  have head : backward ([b]++a) y=f B := by rw [backward_append,rest,first]
  obtain ⟨v,z,len,lo,hi,word,neg⟩ := sparse_tail ([b]++a) ylo yhi head
    (N:=N) (by simp only [List.length_append,List.length_singleton]; omega)
  let w := block 0 B++(([b]++a)++v)
  have sameBits : w.take s=block 0 s := initial before _
  have initialStep : w.take (B+1)=block 0 B++[b] := by
    dsimp [w]
    rw [List.take_append_eq_append_take,block_length,List.take_of_length_le (by simp)]
    simp
  have diff : w≠block 0 N := by
    intro eq
    rw [eq,block_take (by omega : B+1≤N),block_snoc,Nat.zero_add] at initialStep
    exact wrong (by simpa using (List.append_cancel_left initialStep).symm)
  refine ⟨w,z,len,sameBits,diff,?_,lo,hi,word,neg⟩
  rw [←len]
  exact (low_precision (by rw [len]; omega)).mpr sameBits

#print axioms next_odd
#print axioms low_precision
#print axioms prescribed
#print axioms prescribed_distinct

end Antihydra.RealFiberPrecision
