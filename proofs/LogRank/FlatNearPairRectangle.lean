import proofs.LogRank.FlatDisagreementMode

/-! A physical row comparison in a flat sign table produces an actual
biased rectangle. If the comparison outcome has mass δ and the flat
squared singular value is v, the rectangle has mass at least v/8 and
absolute sign bias at least √(v/(2δ)). Its column set is one of the two
anchor-sign slices inside the outcome. Only row balance is needed. -/

namespace LogRank.FlatNearPairRectangle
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

private theorem test_energy (p : Law X) (q : Law Y) (S : X → Y → ℝ) (h : Y → ℝ)
    (g : X → ℝ) (hg : ∀ x,g x=q.avg (fun y ↦ S x y*h y)) :
    p.avg (fun x ↦ (g x)^2) =
    q.avg (fun y ↦ h y*p.avg (fun x ↦ S x y*g x)) := by
  calc _ = p.avg (fun x ↦ q.avg (fun y ↦ g x*(S x y*h y))) := by
            congr 1; funext x; rw [Law.scale,←hg,pow_two]
       _ = q.avg (fun y ↦ p.avg (fun x ↦ h y*(S x y*g x))) := by
            rw [Law.swap]; congr 1; funext y; congr 1; funext x; ring
       _ = _ := by simp_rw [Law.scale]

/-- Exact squared conditional response to the physical anchor sign. -/
theorem response_energy (p : Law X) (q : Law Y) (S : X → Y → ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) {v : ℝ} (flat : Flat p q S v)
    (a b : X) (s : ℝ) (hs : s=1 ∨ s= -1) (hp : 0<q.prob (fiber S a b s)) :
    p.avg (fun x ↦ ((q.condition _ hp).avg (fun y ↦ S x y*S a y))^2) =
      v/q.prob (fiber S a b s) := by
  let D := fiber S a b s
  let δ := q.prob D
  let d := q.condition D hp
  let g (x : X) := d.avg (fun y ↦ S x y*S a y)
  change p.avg (fun x ↦ (g x)^2)=v/δ
  rw [test_energy p d S (S a) g (fun _ ↦ rfl),←d.const (v/δ)]
  apply sum_congr rfl
  intro y _
  by_cases hy:y∈D
  · have e : p.avg (fun x ↦ S x y*g x)=v/δ*S a y := branch_mode p q S signs flat a b s hs hp y hy
    change d.weight y*(S a y*p.avg (fun x ↦ S x y*g x))=d.weight y*(v/δ)
    rw [e]
    rcases signs a y with h|h <;> simp [h]
  · have z : d.weight y=0 := by simp [d,Law.condition,hy]
    simp [z]

private theorem avg_add (p : Law X) (f g : X→ℝ) :
    p.avg (fun x ↦ f x+g x)=p.avg f+p.avg g := by simp only [Law.avg,mul_add,sum_add_distrib]

private theorem mask (p : Law X) (f : X → Prop) [DecidablePred f] :
    p.avg (fun x ↦ if f x then (1:ℝ) else 0)=p.prob (univ.filter f) := by
  simp [Law.avg,Law.prob,mul_ite,sum_filter]

private theorem heavy (p : Law X) (g : X → ℝ) (unit : ∀ x,-1≤g x ∧ g x≤1)
    (t : ℝ) (energy : p.avg (fun x ↦ (g x)^2)=2*t^2) :
    ∃ A : Finset X,t^2/2≤p.prob A ∧ t*p.prob A≤|restricted p A g| := by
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
  have cover : t^2≤p.prob U+p.prob V := by
    have e := p.mono each
    rw [energy,avg_add,avg_add,p.const,mask,mask] at e
    change 2*t^2≤t^2+p.prob U+p.prob V at e
    linarith
  by_cases wide:t^2/2≤p.prob U
  · refine ⟨U,wide,(le_trans ?_ (le_abs_self _))⟩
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

private theorem mass_slices (q : Law Y) (D : Finset Y) (h : Y → ℝ)
    (signs : ∀ y,h y=1 ∨ h y= -1) (zero : restricted q D h=0) :
    q.prob (D.filter (fun y ↦ h y=1))=q.prob D/2 ∧
    q.prob (D.filter (fun y ↦ h y= -1))=q.prob D/2 := by
  obtain ⟨add,sub⟩ := split_sign q D h signs (fun _ ↦ 1)
  simp only [restricted,mul_one,one_mul] at add sub zero
  unfold Law.prob
  constructor <;> linarith

private def charge (p : Law X) (q : Law Y) (S : X → Y → ℝ) (A : Finset X) (C : Finset Y) :=
  restricted p A (fun x ↦ restricted q C (S x))

private theorem slice_gap (p : Law X) (q : Law Y) (S : X → Y → ℝ) (A : Finset X) (D : Finset Y)
    (h : Y → ℝ) (signs : ∀ y,h y=1 ∨ h y= -1) (hp : 0<q.prob D) :
    charge p q S A (D.filter (fun y ↦ h y=1))-charge p q S A (D.filter (fun y ↦ h y= -1)) =
    q.prob D * restricted p A (fun x ↦ (q.condition D hp).avg (fun y ↦ S x y*h y)) := by
  unfold charge restricted
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [←mul_sub,mul_left_comm (q.prob D)]
  congr 1
  exact (split_sign q D h signs (S x)).2.trans (cond q D hp _).symm

/-- Some anchor-sign slice and physical row set have product mass at
least v/8 and absolute conditional sign bias at least √(v/(2δ)). -/
theorem rectangle (p : Law X) (q : Law Y) (S : X → Y → ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (rows : ∀ x,q.avg (S x)=0)
    {v : ℝ} (vp : 0<v) (flat : Flat p q S v)
    (a b : X) (s : ℝ) (hs : s=1 ∨ s= -1) (hp : 0<q.prob (fiber S a b s)) :
    ∃ A : Finset X,∃ e : ℝ,(e=1 ∨ e= -1) ∧
      let D := fiber S a b s
      let C := D.filter (fun y ↦ S a y=e)
      q.prob C=q.prob D/2 ∧
      v/8≤p.prob A*q.prob C ∧ Real.sqrt (v/(2*q.prob D)) ≤
        |(∑ x∈A,p.weight x*(∑ y∈C,q.weight y*S x y))/(p.prob A*q.prob C)| := by
  let D := fiber S a b s
  let δ := q.prob D
  let d := q.condition D hp
  let g (x : X) := d.avg (fun y ↦ S x y*S a y)
  let t := Real.sqrt (v/(2*δ))
  have dp : 0<δ := hp
  have sq : t^2=v/(2*δ) := Real.sq_sqrt (by positivity)
  have en : p.avg (fun x ↦ (g x)^2)=2*t^2 := by
    rw [sq,response_energy p q S signs flat a b s hs hp]; change v/δ=2*(v/(2*δ)); ring
  have unit (x : X) : -1≤g x ∧ g x≤1 := by
    have pair (y : Y) : (-1:ℝ)≤S x y*S a y ∧ S x y*S a y≤1 := by
      rcases signs x y with u|u <;> rcases signs a y with w|w <;> norm_num [u,w]
    exact ⟨(d.const _).symm.le.trans (d.mono (fun y ↦ (pair y).1)),
      (d.mono (fun y ↦ (pair y).2)).trans_eq (d.const _)⟩
  obtain ⟨A,wide,chunk⟩ := heavy p g unit t en
  let C (e : ℝ) := D.filter (fun y ↦ S a y=e)
  have zero : restricted q D (S a)=0 := by
    rw [←cond q D hp,centered_anchor q S signs rows a b s hs hp,mul_zero]
  have sizes := mass_slices q D (S a) (signs a) zero
  have mass (e : ℝ) (he : e=1 ∨ e= -1) : q.prob (C e)=δ/2 := by
    rcases he with rfl|rfl; exact sizes.1; exact sizes.2
  have rm : v/8≤p.prob A*(δ/2) := by
    have id : (t^2/2)*δ=v/4 := by rw [sq]; field_simp; ring
    have e := mul_le_mul_of_nonneg_right wide dp.le
    rw [id] at e
    linarith
  have spread : δ*(t*p.prob A)≤|charge p q S A (C 1)|+|charge p q S A (C (-1))| := by
    refine (mul_le_mul_of_nonneg_left chunk dp.le).trans ?_
    rw [←abs_of_pos dp,←abs_mul]
    exact (congrArg abs (slice_gap p q S A D (S a) (signs a) hp).symm).le.trans (abs_sub _ _)
  have some : ∃ e : ℝ,(e=1 ∨ e= -1) ∧ t*(p.prob A*(δ/2))≤|charge p q S A (C e)| := by
    rcases le_total |charge p q S A (C 1)| |charge p q S A (C (-1))| with h|h
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    · exact ⟨1,Or.inl rfl,by linarith⟩
  obtain ⟨e,he,boost⟩ := some
  refine ⟨A,e,he,mass e he,?_,?_⟩
  · change v/8≤p.prob A*q.prob (C e)
    rwa [mass e he]
  · change t≤|charge p q S A (C e)/(p.prob A*q.prob (C e))|
    rw [mass e he,abs_div,abs_of_pos (show 0<p.prob A*(δ/2) by linarith)]
    exact (le_div_iff₀ (by linarith)).mpr boost

end
end LogRank.FlatNearPairRectangle
