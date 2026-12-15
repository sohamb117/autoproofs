import proofs.LogRank.FlatDisagreementMode

/-! A rectangle obtained from the observed conditional response on any
positive-mass column set D. For any sign test h on the columns and a sign
table S, put W = E_x (E_{y | D} S(x,y) h(y))². Some actual sign slice of
D and some row set have product mass at least Pr(D) W / 8 and absolute
sign bias at least √(W/2). Neither the test nor the table needs balance.
The physical row-pair case uses the unnormalized response of
FlatDisagreementMode and states the result in terms of its measured
Rayleigh quotient γ. If the signed response instead has row variance
V>0 and the initial signed event mean is m, variance_rectangle retains
the starting bias: its rectangle has mass at least Pr(D) V / 8 and
absolute sign bias at least √(m²+V/2). -/

namespace LogRank.ObservedPairRectangle
open Finset BicliqueProbeBounds FlatDisagreementMode
open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

private def restricted (p : Law X) (A : Finset X) (f : X → ℝ) := ∑ x∈A,p.weight x*f x

private theorem cond (p : Law X) (A : Finset X) (hp : 0<p.prob A) (f : X → ℝ) :
    p.prob A*(p.condition A hp).avg f=restricted p A f := by
  simp only [Law.avg,Law.condition,restricted,mul_sum]
  conv_rhs => rw [←univ_inter A,←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx:x∈A <;> simp [hx,←mul_assoc,mul_div_cancel₀, hp.ne']

private theorem avg_add (p : Law X) (f g : X→ℝ) :
    p.avg (fun x ↦ f x+g x)=p.avg f+p.avg g := by simp only [Law.avg,mul_add,sum_add_distrib]

private theorem mask (p : Law X) (f : X → Prop) [DecidablePred f] :
    p.avg (fun x ↦ if f x then (1:ℝ) else 0)=p.prob (univ.filter f) := by
  simp [Law.avg,Law.prob,mul_ite,sum_filter]

private theorem choose_rows (p : Law X) (g : X → ℝ) (unit : ∀ x,-1≤g x ∧ g x≤1)
    (t : ℝ) : ∃ A : Finset X,p.avg (fun x ↦ (g x)^2)≤t^2+2*p.prob A ∧
      t*p.prob A≤|restricted p A g| := by
  let U := univ.filter (fun x ↦ t≤g x)
  let V := univ.filter (fun x ↦ g x≤ -t)
  have each (x : X) : (g x)^2≤t^2+(if t≤g x then (1:ℝ) else 0)+(if g x≤ -t then 1 else 0) := by
    have sq : (g x)^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr (unit x).2) (show 0≤g x+1 by linarith [(unit x).1])]
    by_cases u:t≤g x
    · by_cases v:g x≤ -t <;> simp [u,v] <;> linarith [sq_nonneg t]
    · by_cases v:g x≤ -t
      · simp [u,v]; linarith [sq_nonneg t]
      · simp [u,v]
        nlinarith [mul_nonneg (show 0≤t-g x by linarith) (show 0≤t+g x by linarith)]
  have cover : p.avg (fun x ↦ (g x)^2)≤t^2+p.prob U+p.prob V := by
    have e := p.mono each
    rw [avg_add,avg_add,p.const,mask,mask] at e
    exact e
  by_cases larger:p.prob V≤p.prob U
  · refine ⟨U,by linarith,(le_trans ?_ (le_abs_self _))⟩
    unfold restricted Law.prob
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (p.nonneg x))
  · refine ⟨V,by linarith,(le_trans ?_ (neg_le_abs _))⟩
    unfold restricted Law.prob
    rw [mul_sum,←sum_neg_distrib]
    apply sum_le_sum
    intro x hx
    have e := mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (p.nonneg x)
    linarith

private theorem split_sign (p : Law X) (A : Finset X) (h : X → ℝ)
    (signs : ∀ x,h x=1 ∨ h x= -1) (f : X → ℝ) :
    restricted p (A.filter (fun x ↦ h x=1)) f+restricted p (A.filter (fun x ↦ h x= -1)) f =
      restricted p A f ∧
    restricted p (A.filter (fun x ↦ h x=1)) f-restricted p (A.filter (fun x ↦ h x= -1)) f =
      restricted p A (fun x ↦ f x*h x) := by
  unfold restricted
  simp only [sum_filter,←sum_add_distrib,←sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro x _ <;>
    rcases signs x with h|h <;> norm_num [h]


private theorem prob_pos_or_zero (p : Law X) (A : Finset X) : 0≤p.prob A :=
  sum_nonneg (fun x _ ↦ p.nonneg x)

private theorem restricted_le (p : Law X) (A : Finset X) (f : X → ℝ)
    (unit : ∀ x,-1≤f x ∧ f x≤1) : |restricted p A f|≤p.prob A := by
  apply abs_le.mpr
  constructor
  · unfold restricted Law.prob
    rw [←sum_neg_distrib]
    exact sum_le_sum (fun x _ ↦ by nlinarith [mul_nonneg (p.nonneg x) (show 0≤f x+1 by linarith [(unit x).1])])
  · exact sum_le_sum (fun x _ ↦ (mul_le_mul_of_nonneg_left (unit x).2 (p.nonneg x)).trans_eq (mul_one _))

private def sliceMean (q : Law Y) (C : Finset Y) (f : Y → ℝ) := restricted q C f/q.prob C

private theorem slice_unit (q : Law Y) (C : Finset Y) (f : Y → ℝ)
    (unit : ∀ y,-1≤f y ∧ f y≤1) : |sliceMean q C f|≤1 := by
  rcases (prob_pos_or_zero q C).eq_or_lt with z|pos
  · simp [sliceMean,←z]
  · rw [sliceMean,abs_div,abs_of_pos pos]
    exact (div_le_iff₀ pos).mpr (by simpa using restricted_le q C f unit)

private theorem slice_recovers (q : Law Y) (C : Finset Y) (f : Y → ℝ)
    (unit : ∀ y,-1≤f y ∧ f y≤1) : q.prob C*sliceMean q C f=restricted q C f := by
  rcases (prob_pos_or_zero q C).eq_or_lt with z|pos
  · have h := restricted_le q C f unit
    rw [←z,abs_nonpos_iff] at h
    simp [←z,h]
  · exact mul_div_cancel₀ _ pos.ne'

/-- The normalized sign bias on a physical rectangle. -/
def bias (p : Law X) (q : Law Y) (S : X → Y → ℝ) (A : Finset X) (C : Finset Y) :=
  |(∑ x∈A,p.weight x*(∑ y∈C,q.weight y*S x y))/(p.prob A*q.prob C)|

private def sliceEnergy (p : Law X) (q : Law Y) (S : X → Y → ℝ) (D : Finset Y)
    (h : Y → ℝ) :=
  let C (e : ℝ) := D.filter (fun y ↦ h y=e)
  let M (e : ℝ) := q.prob (C e)*p.avg (fun x ↦ (sliceMean q (C e) (S x))^2)
  M 1+M (-1)

private theorem extract (p : Law X) (q : Law Y) (S : X → Y → ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (D : Finset Y) (hp : 0<q.prob D)
    (h : Y → ℝ) (test : ∀ y,h y=1 ∨ h y= -1) (t W : ℝ) (positive : 0<W)
    (surplus : q.prob D*(t^2+W/2)≤sliceEnergy p q S D h) :
    ∃ A : Finset X,∃ e : ℝ,(e=1 ∨ e= -1) ∧
      let C := D.filter (fun y ↦ h y=e)
      0<p.prob A*q.prob C ∧ q.prob D*W/8≤p.prob A*q.prob C ∧ t≤bias p q S A C := by
  let δ := q.prob D
  let C (e : ℝ) := D.filter (fun y ↦ h y=e)
  let m (e : ℝ) := q.prob (C e)
  let f (e : ℝ) (x : X) := sliceMean q (C e) (S x)
  have mp (e : ℝ) : 0≤m e := prob_pos_or_zero q (C e)
  have partition : m 1 + m (-1)=δ := by
    have u := (split_sign q D h test (fun _ ↦ 1)).1
    simpa only [m,C,δ,Law.prob,restricted,mul_one] using u
  have unit (x : X) (y : Y) : -1≤S x y ∧ S x y≤1 := by
    rcases signs x y with u|u <;> norm_num [u]
  have recovers (e : ℝ) (x : X) : m e*f e x=restricted q (C e) (S x) := slice_recovers q (C e) (S x) (unit x)
  have dp : 0<δ := hp
  have J : δ*(t^2+W/2) ≤ m 1*p.avg (fun x ↦ (f 1 x)^2)+m (-1)*p.avg (fun x ↦ (f (-1) x)^2) := surplus
  have select (e : ℝ) := choose_rows p (f e)
    (fun x ↦ abs_le.mp (slice_unit q (C e) (S x) (unit x))) t
  choose A rowEnergy rowBias using select
  let area (e : ℝ) := p.prob (A e)*m e
  have totalArea : δ*W/8≤(area 1+area (-1))/2 := by
    have P := mul_le_mul_of_nonneg_left (rowEnergy 1) (mp 1)
    have N := mul_le_mul_of_nonneg_left (rowEnergy (-1)) (mp (-1))
    have sizes := congrArg (fun k : ℝ ↦ k*t^2) partition
    change (m 1+m (-1))*t^2=δ*t^2 at sizes
    unfold area
    nlinarith [J,P,N,sizes]
  obtain ⟨e,he,big⟩ : ∃ e : ℝ,(e=1 ∨ e= -1) ∧ δ*W/8≤area e := by
    rcases le_total (area 1) (area (-1)) with le|le
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    · exact ⟨1,Or.inl rfl,by linarith⟩
  have pos : 0<area e := (show 0<δ*W/8 by positivity).trans_le big
  refine ⟨A e,e,he,pos,big,?_⟩
  change t≤|(∑ x∈A e,p.weight x*(∑ y∈C e,q.weight y*S x y))/area e|
  rw [abs_div,abs_of_pos pos]
  apply (le_div_iff₀ pos).mpr
  have charge : (∑ x∈A e,p.weight x*(∑ y∈C e,q.weight y*S x y))=m e*restricted p (A e) (f e) := by
    unfold restricted; rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm,mul_comm (m e) (f e x)]
    simp only [←mul_comm (m e) (f e x),recovers]
    rfl
  rw [charge,abs_mul,abs_of_nonneg (mp e)]
  exact (show t*area e=m e*(t*p.prob (A e)) by unfold area; ring).le.trans
    (mul_le_mul_of_nonneg_left (rowBias e) (mp e))

/-- A column event and a sign test produce a physical rectangle with
controlled mass and bias. The energy W is measured in the conditioned law. -/
theorem event_rectangle (p : Law X) (q : Law Y) (S : X → Y → ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (D : Finset Y) (hp : 0<q.prob D)
    (h : Y → ℝ) (test : ∀ y,h y=1 ∨ h y= -1) (W : ℝ)
    (observed : p.avg (fun x ↦ ((q.condition D hp).avg (fun y ↦ S x y*h y))^2)=W) :
    ∃ A : Finset X,∃ e : ℝ,(e=1 ∨ e= -1) ∧
      let C := D.filter (fun y ↦ h y=e)
      0<p.prob A*q.prob C ∧ q.prob D*W/8≤p.prob A*q.prob C ∧
        Real.sqrt (W/2)≤bias p q S A C := by
  let δ := q.prob D
  let C (e : ℝ) := D.filter (fun y ↦ h y=e)
  let m (e : ℝ) := q.prob (C e)
  let f (e : ℝ) (x : X) := sliceMean q (C e) (S x)
  let g (x : X) := (q.condition D hp).avg (fun y ↦ S x y*h y)
  have mp (e : ℝ) : 0≤m e := prob_pos_or_zero q (C e)
  have partition : m 1 + m (-1)=δ := by
    have u := (split_sign q D h test (fun _ ↦ 1)).1
    simpa only [m,C,δ,Law.prob,restricted,mul_one] using u
  have unit (x : X) (y : Y) : -1≤S x y ∧ S x y≤1 := by
    rcases signs x y with u|u <;> norm_num [u]
  have recovers (e : ℝ) (x : X) : m e*f e x=restricted q (C e) (S x) := slice_recovers q (C e) (S x) (unit x)
  have split (x : X) : δ*g x=m 1*f 1 x-m (-1)*f (-1) x := by
    rw [recovers,recovers]
    exact (cond q D hp _).trans (split_sign q D h test (S x)).2.symm
  have dp : 0<δ := hp
  have weighted (x : X) : δ*(g x)^2≤m 1*(f 1 x)^2+m (-1)*(f (-1) x)^2 := by
    apply le_of_mul_le_mul_left (a:=δ) _ dp
    calc δ*(δ*(g x)^2) = (δ*g x)^2 := by ring
         _ = (m 1*f 1 x-m (-1)*f (-1) x)^2 := by rw [split]
         _ ≤ δ*(m 1*(f 1 x)^2+m (-1)*(f (-1) x)^2) := by
           rw [←partition]
           nlinarith [mul_nonneg (mul_nonneg (mp 1) (mp (-1))) (sq_nonneg (f 1 x+f (-1) x))]
  have J := p.mono weighted
  rw [Law.scale,avg_add,Law.scale,Law.scale,show p.avg (fun x ↦ (g x)^2)=W from observed] at J
  have wp : 0≤W := observed ▸ p.pos (fun _ ↦ sq_nonneg _)
  rcases wp.eq_or_lt with zero|positive
  · have some : ∃ e : ℝ,(e=1 ∨ e= -1) ∧ 0<m e := by
      by_cases hm:0<m 1
      · exact ⟨1,Or.inl rfl,hm⟩
      · exact ⟨-1,Or.inr rfl,by linarith⟩
    obtain ⟨e,he,hm⟩ := some
    refine ⟨univ,e,he,?_,?_,?_⟩
    · rw [show p.prob univ=1 from p.total,one_mul]; exact hm
    · rw [←zero,mul_zero,zero_div,show p.prob univ=1 from p.total,one_mul]; exact hm.le
    · rw [←zero,zero_div,Real.sqrt_zero]
      exact abs_nonneg _
  let t := Real.sqrt (W/2)
  have sq : t^2=W/2 := Real.sq_sqrt (by positivity)
  apply extract p q S signs D hp h test t W positive
  change δ*(t^2+W/2)≤_
  rw [sq,show W/2+W/2=W by ring]
  exact J

/-- Variance under a finite probability law. -/
def variance (p : Law X) (f : X → ℝ) := p.avg (fun x ↦ (f x-p.avg f)^2)

private theorem avg_sub (p : Law X) (f g : X → ℝ) :
    p.avg (fun x ↦ f x-g x)=p.avg f-p.avg g := by simp only [Law.avg,mul_sub,sum_sub_distrib]

private theorem variance_eq (p : Law X) (f : X → ℝ) :
    variance p f=p.avg (fun x ↦ (f x)^2)-(p.avg f)^2 := by
  have elem (x : X) : (f x-p.avg f)^2 = ((f x)^2-(2*p.avg f)*f x)+(p.avg f)^2 := by ring
  unfold variance
  rw [show (fun x ↦ (f x-p.avg f)^2)=_ from funext elem,avg_add,avg_sub,Law.scale,Law.const]
  ring

private theorem weighted_square {a b d u v z : ℝ} (ap : 0≤a) (bp : 0≤b)
    (dp : 0<d) (total : a+b=d) (sum : d*z=a*u-b*v) : d*z^2≤a*u^2+b*v^2 := by
  apply le_of_mul_le_mul_left (a:=d) _ dp
  calc d*(d*z^2)=(d*z)^2 := by ring
       _=(a*u-b*v)^2 := by rw [sum]
       _≤d*(a*u^2+b*v^2) := by
         rw [←total]
         nlinarith [mul_nonneg (mul_nonneg ap bp) (sq_nonneg (u+v))]

/-- A positive variance in the signed conditional row response yields an
increment over the absolute starting bias, at a cost proportional to
that variance in product mass. -/
theorem variance_rectangle (p : Law X) (q : Law Y) (S : X → Y → ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (D : Finset Y) (hp : 0<q.prob D)
    (h : Y → ℝ) (test : ∀ y,h y=1 ∨ h y= -1) (V : ℝ) (vp : 0<V)
    (observed : variance p (fun x ↦ (q.condition D hp).avg (fun y ↦ S x y*h y))=V) :
    let base := p.avg (fun x ↦ (q.condition D hp).avg (S x))
    ∃ A : Finset X,∃ e : ℝ,(e=1 ∨ e= -1) ∧
      let C := D.filter (fun y ↦ h y=e)
      0<p.prob A*q.prob C ∧ q.prob D*V/8≤p.prob A*q.prob C ∧
        Real.sqrt (base^2+V/2)≤bias p q S A C := by
  let δ := q.prob D
  let C (e : ℝ) := D.filter (fun y ↦ h y=e)
  let m (e : ℝ) := q.prob (C e)
  let f (e : ℝ) (x : X) := sliceMean q (C e) (S x)
  have mp (e : ℝ) : 0≤m e := prob_pos_or_zero q (C e)
  have partition : m 1 + m (-1)=δ := by
    have u := (split_sign q D h test (fun _ ↦ 1)).1
    simpa only [m,C,δ,Law.prob,restricted,mul_one] using u
  have unit (x : X) (y : Y) : -1≤S x y ∧ S x y≤1 := by
    rcases signs x y with u|u <;> norm_num [u]
  have recovers (e : ℝ) (x : X) : m e*f e x=restricted q (C e) (S x) := slice_recovers q (C e) (S x) (unit x)
  let g (x : X) := (q.condition D hp).avg (fun y ↦ S x y*h y)
  let k (x : X) := (q.condition D hp).avg (S x)
  let base := p.avg k
  let μ (e : ℝ) := p.avg (f e)
  have dp : 0<δ := hp
  have signedRow (x : X) : δ*g x=m 1*f 1 x-m (-1)*f (-1) x := by
    rw [recovers,recovers]
    exact (cond q D hp _).trans (split_sign q D h test (S x)).2.symm
  have ordinaryRow (x : X) : δ*k x=m 1*f 1 x+m (-1)*f (-1) x := by
    rw [recovers,recovers]
    exact (cond q D hp _).trans (split_sign q D h test (S x)).1.symm
  have signedMean : δ*p.avg g=m 1*μ 1-m (-1)*μ (-1) := by
    have e := congrArg p.avg (funext signedRow)
    simpa only [Law.scale,avg_sub] using e
  have ordinaryMean : δ*base=m 1*μ 1+m (-1)*μ (-1) := by
    have e := congrArg p.avg (funext ordinaryRow)
    simpa only [Law.scale,avg_add] using e
  have level := weighted_square (u:=μ 1) (v:= -μ (-1)) (z:=base) (mp 1) (mp (-1)) dp partition
    (by simpa using ordinaryMean)
  rw [neg_sq] at level
  have centered (x : X) : δ*(g x-p.avg g)^2≤
      m 1*(f 1 x-μ 1)^2+m (-1)*(f (-1) x-μ (-1))^2 := by
    apply weighted_square (mp 1) (mp (-1)) dp partition
    linarith [signedRow x,signedMean]
  have var := p.mono centered
  rw [Law.scale,avg_add,Law.scale,Law.scale] at var
  change δ*variance p g≤m 1*variance p (f 1)+m (-1)*variance p (f (-1)) at var
  rw [show variance p g=V from observed,variance_eq,variance_eq] at var
  let t := Real.sqrt (base^2+V/2)
  have sq : t^2=base^2+V/2 := Real.sq_sqrt (by positivity)
  apply extract p q S signs D hp h test t V vp
  change δ*(t^2+V/2)≤m 1*p.avg (fun x ↦ (f 1 x)^2)+m (-1)*p.avg (fun x ↦ (f (-1) x)^2)
  rw [sq]
  dsimp only [μ] at level
  nlinarith [var,level]

/-- Observed Rayleigh quotient of the anchor restricted to one physical
row-comparison fiber. Its denominator is the squared norm of the restricted
input sign. -/
def quotient (p : Law X) (q : Law Y) (S : X → Y → ℝ) (a b : X) (s : ℝ) :=
  FlatDisagreementMode.energy p q S a b s/q.prob (fiber S a b s)

/-- Directly measured, without spectral or margin hypotheses: for every
positive-mass comparison fiber, some anchor-sign slice yields a rectangle
of mass at least γ/8 and absolute sign bias at least √(γ/(2δ)). -/
theorem rectangle (p : Law X) (q : Law Y) (S : X → Y → ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (a b : X) (s : ℝ) (hp : 0<q.prob (fiber S a b s)) :
    ∃ A : Finset X,∃ e : ℝ,(e=1 ∨ e= -1) ∧
      let D := fiber S a b s
      let C := D.filter (fun y ↦ S a y=e)
      let γ := quotient p q S a b s
      0<p.prob A*q.prob C ∧ γ/8≤p.prob A*q.prob C ∧
        Real.sqrt (γ/(2*q.prob D))≤bias p q S A C := by
  let D := fiber S a b s
  let δ := q.prob D
  let γ := quotient p q S a b s
  let g (x : X) := (q.condition D hp).avg (fun y ↦ S x y*S a y)
  let W := p.avg (fun x ↦ (g x)^2)
  have dp : δ≠0 := hp.ne'
  have raw : FlatDisagreementMode.energy p q S a b s = δ^2*W := by
    unfold FlatDisagreementMode.energy W
    rw [←Law.scale]
    congr 1; funext x; rw [←mul_pow,←conditioned_response q S a b s hp x]
  have observed : δ*W=γ := by unfold γ quotient; rw [raw]; change _=_/δ; field_simp; ring
  obtain ⟨A,e,he,pos,mass,gain⟩ := event_rectangle p q S signs D hp (S a) (signs a) W rfl
  refine ⟨A,e,he,pos,?_,?_⟩
  · change γ/8≤_
    rw [←observed]; exact mass
  · have same : γ/(2*δ)=W/2 := by rw [←observed]; field_simp; ring
    change Real.sqrt (γ/(2*δ))≤_
    rw [same]; exact gain

end
end LogRank.ObservedPairRectangle
