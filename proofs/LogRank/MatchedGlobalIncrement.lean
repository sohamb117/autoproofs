import proofs.LogRank.MatchedVarianceRectangle

/-! The complement of a physical comparison event restores the unsliced
sign bias as the reference value. Every stationary family of row differences
with positive average disagreement gives an actual squared-bias increment
bounded in terms of the difference rank and maximum disagreement. -/
namespace LogRank.MatchedGlobalIncrement
open Finset Matrix FlatDisagreementMode MatchedComparisonEnergy
open BicliqueProbeBounds (Law)
open ObservedPairRectangle (bias variance)
open scoped Classical
noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

private theorem restricted_mean (q : Law Y) (D : Finset Y) (hp : 0<q.prob D) (f : Y→ℝ) :
    q.prob D*(q.condition D hp).avg f=∑ y∈D,q.weight y*f y := by
  simp only [Law.avg,Law.condition,mul_sum]
  conv_rhs => rw [←univ_inter D,←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases hy:y∈D <;> simp [hy,←mul_assoc,mul_div_cancel₀,hp.ne']

/-- A sign test with conditioned row variance V on an event of mass δ
produces a rectangle with area ≥δV/8 and squared bias ≥global mean²+δV/4. -/
theorem event (p : Law X) (q : Law Y) (S : X→Y→ℝ) (signs : ∀ x y,S x y=1 ∨ S x y= -1)
    (D : Finset Y) (hp : 0<q.prob D) (h : Y→ℝ) (test : ∀ y,h y=1 ∨ h y= -1)
    (V : ℝ) (vp : 0<V) (observed : variance p (fun x ↦ (q.condition D hp).avg (fun y ↦ S x y*h y))=V) :
    ∃ A : Finset X, ∃ C : Finset Y, q.prob D*V/8≤p.prob A*q.prob C ∧
      (p.avg (fun x ↦ q.avg (S x)))^2+q.prob D*V/4≤(bias p q S A C)^2 := by
  classical
  let f (y : Y) := p.avg (fun x ↦ S x y)
  let δ := q.prob D
  let c := q.prob Dᶜ
  let a := (q.condition D hp).avg f
  let z := q.avg f
  let R := ∑ y∈Dᶜ,q.weight y*f y
  let t := R/c
  have dp : 0<δ := hp
  have cp : 0≤c := sum_nonneg (fun y _ ↦ q.nonneg y)
  have masses : δ+c=1 := (sum_add_sum_compl D q.weight).trans q.total
  have unit (y : Y) : |f y|≤1 := by
    apply abs_le.mpr
    constructor
    · simpa only [p.const] using p.mono (f:=fun _ ↦ (-1:ℝ)) (g:=fun x ↦ S x y)
        (fun x ↦ by rcases signs x y with e|e <;> norm_num [e])
    · simpa only [p.const] using p.mono (f:=fun x ↦ S x y) (g:=fun _ ↦ (1:ℝ))
        (fun x ↦ by rcases signs x y with e|e <;> norm_num [e])
  have bound : |R|≤c := by
    apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
    rw [abs_mul,abs_of_nonneg (q.nonneg y)]
    simpa using mul_le_mul_of_nonneg_left (unit y) (q.nonneg y)
  have rec : c*t=R := by
    rcases cp.eq_or_lt with zero|pos
    · have r : R=0 := abs_nonpos_iff.mp (bound.trans_eq zero.symm)
      simp [t,←zero,r]
    · exact mul_div_cancel₀ _ pos.ne'
  have tup : t^2≤1 := by
    apply (sq_le_one_iff_abs_le_one _).mpr
    rcases cp.eq_or_lt with zero|pos
    · simp [t,←zero]
    · change |R/c|≤1
      rw [abs_div,abs_of_pos pos]; exact (div_le_one pos).mpr bound
  have split : δ*a+c*t=z := by
    rw [rec,show δ*a=∑ y∈D,q.weight y*f y from restricted_mean q D hp f]
    exact sum_add_sum_compl D _
  have convex : z^2≤δ*a^2+c*t^2 := by
    have gap : δ*a^2+c*t^2-(δ*a+c*t)^2=δ*c*(a-t)^2 := by
      rw [show c=1-δ by linarith]; ring
    rw [split] at gap
    linarith [mul_nonneg (mul_nonneg dp.le cp) (sq_nonneg (a-t))]
  have μEq : p.avg (fun x ↦ q.avg (S x))=z := p.swap q S
  have aEq : p.avg (fun x ↦ (q.condition D hp).avg (S x))=a := p.swap _ S
  obtain ⟨A,e,_,_,mass,gain⟩ := ObservedPairRectangle.variance_rectangle p q S signs D hp h test V vp observed
  let C := D.filter (fun y ↦ h y=e)
  let B := bias p q S A C
  change Real.sqrt ((p.avg (fun x ↦ (q.condition D hp).avg (S x)))^2+V/2)≤B at gain
  rw [aEq] at gain
  have localGain := mul_self_le_mul_self (Real.sqrt_nonneg _) gain
  rw [←sq,Real.sq_sqrt (by positivity),←sq] at localGain
  rw [μEq]
  by_cases first : z^2+δ*V/4≤B^2
  · exact ⟨A,C,mass,first⟩
  have weighted : δ*V/4≤c*(t^2-z^2) := by
    have whe := mul_le_mul_of_nonneg_left localGain dp.le
    have cut := mul_le_mul_of_nonneg_left (le_of_not_ge first) dp.le
    have cap : δ*(δ*V/4)≤δ*V/4 := by
      have hcap : δ≤1 := by linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap (show 0≤δ*V/4 by positivity)
    have identity : z^2=δ*z^2+c*z^2 := by rw [←add_mul,masses,one_mul]
    nlinarith only [whe,cut,cap,convex,identity]
  have area : δ*V/4≤c := weighted.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show t^2-z^2≤1 by linarith [sq_nonneg z]) cp)
  have inc : δ*V/4≤t^2-z^2 := by
    have wpos : 0<c*(t^2-z^2) := (show 0<δ*V/4 by positivity).trans_le weighted
    have growth : 0≤t^2-z^2 := (pos_of_mul_pos_right wpos cp).le
    exact weighted.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show c≤1 by linarith) growth)
  have exterior : bias p q S univ Dᶜ=|t| := by
    unfold bias
    rw [show p.prob univ=1 from p.total,one_mul]
    congr 2
    change (∑ x,p.weight x*(∑ y∈Dᶜ,q.weight y*S x y))=∑ y∈Dᶜ,q.weight y*(∑ x,p.weight x*S x y)
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun y _ ↦ sum_congr rfl (fun x _ ↦ by ring))
  refine ⟨univ,Dᶜ,?_,?_⟩
  · rw [show p.prob univ=1 from p.total,one_mul]
    change δ*V/8≤c
    linarith [mul_pos dp vp]
  · rw [exterior,sq_abs]; linarith

/-- Every stationary family of physical row pairs with positive average
disagreement m and difference rank d forces a rectangle of mass ≥m/(8d)
and a squared-bias gain ≥m/(4d) over the mean of the original full table. -/
theorem rectangle (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (coupling : stationary w p u v)
    (positive : 0<w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (-1)))) :
    let m := w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (-1)))
    let d : ℝ := (pairMatrix S u v (fun _ ↦ -1)).rank
    let μ := p.avg (fun x ↦ q.avg (S x))
    ∃ A : Finset X, ∃ C : Finset Y, m≤8*d*(p.prob A*q.prob C) ∧
      m≤4*d*((bias p q S A C)^2-μ^2) := by
  let D (i : I) := fiber S (u i) (v i) (-1)
  let m := w.avg (fun i ↦ q.prob (D i))
  let d : ℝ := (pairMatrix S u v (fun _ ↦ -1)).rank
  let μ := p.avg (fun x ↦ q.avg (S x))
  obtain ⟨i,hp,vp,raw⟩ := MatchedVarianceRectangle.variance_witness w p q S signs u v coupling positive
  let δ := q.prob (D i)
  let V := variance p (fun x ↦ (q.condition (D i) hp).avg (fun y ↦ S x y*S (u i) y))
  change m≤d*(δ*V) at raw
  change 0<V at vp
  have dr : 0≤d := Nat.cast_nonneg _
  obtain ⟨A,C,mass,inc⟩ := event p q S signs (D i) hp (S (u i)) (signs _) V vp rfl
  change δ*V/8≤p.prob A*q.prob C at mass
  change μ^2+δ*V/4≤(bias p q S A C)^2 at inc
  have hm := mul_le_mul_of_nonneg_left (show δ*V≤8*(p.prob A*q.prob C) by linarith) dr
  have hi := mul_le_mul_of_nonneg_left (show δ*V≤4*((bias p q S A C)^2-μ^2) by linarith) dr
  exact ⟨A,C,raw.trans (hm.trans_eq (by ring)),raw.trans (hi.trans_eq (by ring))⟩

end
end LogRank.MatchedGlobalIncrement
