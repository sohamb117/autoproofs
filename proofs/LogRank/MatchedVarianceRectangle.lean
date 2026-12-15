import proofs.LogRank.MatchedComparisonEnergy

/-! A stationary family of physical row disagreements forces a squared
bias increment relative to the initial event mean. This remains meaningful
on biased interior restrictions with unequal row and column margins. -/
namespace LogRank.MatchedVarianceRectangle

open Finset Matrix FlatDisagreementMode MatchedComparisonEnergy
open BicliqueProbeBounds (Law)
open ObservedPairRectangle (variance bias)
open scoped Classical
noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

private theorem variance_le (p : Law X) (f : X→ℝ) : variance p f≤p.avg (fun x ↦ (f x)^2) := by
  have expand (x : X) : (f x-p.avg f)^2=(f x)^2-(2*p.avg f)*f x+(p.avg f)^2 := by ring
  have avgAdd (g h : X→ℝ) : p.avg (fun x ↦ g x+h x)=p.avg g+p.avg h := by
    simp only [Law.avg,mul_add,sum_add_distrib]
  have avgSub (g h : X→ℝ) : p.avg (fun x ↦ g x-h x)=p.avg g-p.avg h := by
    simp only [Law.avg,mul_sub,sum_sub_distrib]
  unfold variance
  rw [show (fun x ↦ (f x-p.avg f)^2)=_ from funext expand,avgAdd,avgSub,Law.scale,Law.const]
  nlinarith [sq_nonneg (p.avg f)]

private theorem variance_scale (p : Law X) (k : ℝ) (f : X→ℝ) :
    variance p (fun x ↦ k*f x)=k^2*variance p f := by
  change p.avg (fun x ↦ (k*f x-p.avg (fun z ↦ k*f z))^2)=k^2*p.avg (fun x ↦ (f x-p.avg f)^2)
  rw [p.scale k f]
  have eq (x : X) : (k*f x-k*p.avg f)^2=k^2*(f x-p.avg f)^2 := by ring
  rw [show (fun x ↦ (k*f x-k*p.avg f)^2)=_ from funext eq,Law.scale]

/-- Averaging with the disagreement mass as weight produces a physical event
of mass δ and conditional response variance V with δV ≥ m/d. -/
theorem variance_witness (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (coupling : stationary w p u v)
    (positive : 0<w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (-1)))) :
    ∃ i : I,∃ hp : 0<q.prob (fiber S (u i) (v i) (-1)),
      let D := fiber S (u i) (v i) (-1)
      let V := variance p (fun x ↦ (q.condition D hp).avg (fun y ↦ S x y*S (u i) y))
      let m := w.avg (fun j ↦ q.prob (fiber S (u j) (v j) (-1)))
      let d : ℝ := (pairMatrix S u v (fun _ ↦ -1)).rank
      0<V ∧ m≤d*(q.prob D*V) := by
  classical
  let D (i : I) := fiber S (u i) (v i) (-1)
  let m := w.avg (fun i ↦ q.prob (D i))
  let d : ℝ := (pairMatrix S u v (fun _ ↦ -1)).rank
  let Z (i : I) := variance p (response q S (u i) (v i) (-1))
  have inh : Nonempty I := by
    by_contra! empty
    letI : IsEmpty I := ⟨fun i ↦ empty ⟨i⟩⟩
    have h := w.total
    simp at h
  let δ (j : I) := q.prob (D j)
  let T (j : I) := Z j/δ j
  have dn (j : I) : 0≤δ j := sum_nonneg (fun y _ ↦ q.nonneg y)
  have zn (j : I) : 0≤Z j := p.pos (fun _ ↦ sq_nonneg _)
  have recover (j : I) : T j*δ j=Z j := by
    rcases (dn j).eq_or_lt with zero|pos
    · have upper : Z j≤(δ j)^2 := (variance_le p _).trans (energy_le p q S signs (u j) (v j) (-1))
      rw [←zero] at upper
      have z : Z j=0 := by linarith [zn j]
      simp [←zero,z]
    · exact div_mul_cancel₀ _ pos.ne'
  obtain ⟨i,_,maxi⟩ := exists_max_image (univ : Finset I) T univ_nonempty
  have avg := w.mono (fun j ↦ (recover j).symm.le.trans
    (mul_le_mul_of_nonneg_right (maxi j (mem_univ j)) (dn j)))
  rw [w.scale] at avg
  have dr : 0≤d := Nat.cast_nonneg _
  have raw : m^2≤d*(T i*m) := (forced_variance w p q S signs u v coupling).trans
    (mul_le_mul_of_nonneg_left avg dr)
  have big : m≤d*T i := le_of_mul_le_mul_right (a:=m) (by nlinarith only [raw]) positive
  have tp : 0<T i := by
    by_contra! no
    linarith [mul_nonpos_of_nonneg_of_nonpos dr no]
  have hp : 0<δ i := by
    rcases (dn i).eq_or_lt with zero|pos
    · simp [T,←zero] at tp
    · exact pos
  let g (x : X) := (q.condition (D i) hp).avg (fun y ↦ S x y*S (u i) y)
  let V := variance p g
  have scaling : Z i= (δ i)^2*V := by
    change variance p (response q S (u i) (v i) (-1))=_
    rw [show response q S (u i) (v i) (-1)=(fun x ↦ δ i*g x) from
      funext (fun x ↦ (conditioned_response q S (u i) (v i) (-1) hp x).symm)]
    exact variance_scale p (δ i) g
  have val : T i=δ i*V := by
    change Z i/δ i=_
    rw [scaling]; field_simp [hp.ne']; ring
  have vp : 0<V := by rw [val] at tp; exact pos_of_mul_pos_right tp hp.le
  exact ⟨i,hp,vp,by simpa only [val] using big⟩

/-- In an exactly flat table of squared singular value λ, every stationary
family has average disagreement m ≤ dλ. In particular λ=1/r prevents
any choice of pairs from improving the ratio m/d beyond 1/r. -/
theorem flat_ceiling (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (coupling : stationary w p u v)
    (level : ℝ) (lp : 0<level) (flat : Flat p q S level) :
    w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (-1)))≤
      ((pairMatrix S u v (fun _ ↦ -1)).rank:ℝ)*level := by
  let m := w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (-1)))
  let d : ℝ := (pairMatrix S u v (fun _ ↦ -1)).rank
  have dr : 0≤d := Nat.cast_nonneg _
  by_cases mp : 0<m
  · obtain ⟨i,hp,_,raw⟩ := variance_witness w p q S signs u v coupling mp
    let D := fiber S (u i) (v i) (-1)
    let g := applyTable (q.condition D hp) S (S (u i))
    have norm : (q.condition D hp).avg (fun y ↦ (S (u i) y)^2)=1 := by
      rw [show (fun y ↦ (S (u i) y)^2)=(fun _ ↦ (1:ℝ)) by
        funext y; rcases signs (u i) y with e|e <;> norm_num [e],Law.const]
    have upper := restriction_upper p q S lp flat D hp (S (u i))
    rw [norm,mul_one] at upper
    change m≤d*(q.prob D*variance p g) at raw
    exact raw.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (variance_le p g) hp.le).trans upper) dr)
  · exact (le_of_not_gt mp).trans (mul_nonneg dr lp.le)

/-- For a stationary row pairing of difference rank d, write m for its average
disagreement probability and b for an upper bound on all such probabilities.
If m>0, some event D of the pairing and one anchor-sign slice C yield a rectangle
of mass ≥m²/(8db) and squared sign bias ≥(mean on X×D)²+m²/(2db²). -/
theorem rectangle (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (coupling : stationary w p u v)
    (b : ℝ) (cap : ∀ i,q.prob (fiber S (u i) (v i) (-1))≤b)
    (positive : 0<w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (-1)))) :
    ∃ i : I,∃ hp : 0<q.prob (fiber S (u i) (v i) (-1)),∃ A : Finset X,∃ e : ℝ,(e=1 ∨ e= -1) ∧
      let D := fiber S (u i) (v i) (-1)
      let C := D.filter (fun y ↦ S (u i) y=e)
      let m := w.avg (fun j ↦ q.prob (fiber S (u j) (v j) (-1)))
      let d : ℝ := (pairMatrix S u v (fun _ ↦ -1)).rank
      let base := p.avg (fun x ↦ (q.condition D hp).avg (S x))
      0<p.prob A*q.prob C ∧ m^2≤8*d*b*(p.prob A*q.prob C) ∧
        m^2≤2*d*b^2*((bias p q S A C)^2-base^2) := by
  classical
  let D (i : I) := fiber S (u i) (v i) (-1)
  let m := w.avg (fun i ↦ q.prob (D i))
  let d : ℝ := (pairMatrix S u v (fun _ ↦ -1)).rank
  have dr : 0≤d := Nat.cast_nonneg _
  obtain ⟨i,hp,vp,raw⟩ := variance_witness w p q S signs u v coupling positive
  let δ := q.prob (D i)
  let V := variance p (fun x ↦ (q.condition (D i) hp).avg (fun y ↦ S x y*S (u i) y))
  change 0<V at vp
  change m≤d*(δ*V) at raw
  have avgCap : m≤b := (w.mono cap).trans_eq (w.const b)
  obtain ⟨A,e,he,area,mass,gain⟩ := ObservedPairRectangle.variance_rectangle p q S signs (D i) hp
    (S (u i)) (signs (u i)) V vp rfl
  let C := (D i).filter (fun y ↦ S (u i) y=e)
  let base := p.avg (fun x ↦ (q.condition (D i) hp).avg (S x))
  let B := bias p q S A C
  change δ*V/8≤p.prob A*q.prob C at mass
  change Real.sqrt (base^2+V/2)≤B at gain
  have gainSq := mul_self_le_mul_self (Real.sqrt_nonneg _) gain
  rw [←sq,Real.sq_sqrt (by positivity),←sq] at gainSq
  have db : δ≤b := cap i
  have bp := hp.le.trans db
  have mb := mul_le_mul_of_nonneg_right avgCap positive.le
  have scaled := mul_le_mul_of_nonneg_left raw bp
  have areaBound := mul_le_mul_of_nonneg_left mass (mul_nonneg dr bp)
  have gainBound := mul_le_mul_of_nonneg_left gainSq (mul_nonneg (mul_nonneg dr bp) bp)
  have caps := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right db vp.le) (mul_nonneg dr bp)
  exact ⟨i,hp,A,e,he,area,by nlinarith only [mb,scaled,areaBound],
    by nlinarith only [mb,scaled,caps,gainBound]⟩

end
end LogRank.MatchedVarianceRectangle
