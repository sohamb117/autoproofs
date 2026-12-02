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
  let Z (i : I) := variance p (response q S (u i) (v i) (-1))
  have inh : Nonempty I := by
    by_contra! empty
    letI : IsEmpty I := ⟨fun i ↦ empty ⟨i⟩⟩
    have h := w.total
    simp at h
  obtain ⟨i,_,maxi⟩ := exists_max_image (univ : Finset I) Z univ_nonempty
  have avg := w.mono (fun j ↦ maxi j (mem_univ _))
  rw [w.const] at avg
  have dr : 0≤d := Nat.cast_nonneg _
  have big : m^2≤d*Z i := (forced_variance w p q S signs u v coupling).trans (mul_le_mul_of_nonneg_left avg dr)
  have zp : 0<Z i := by
    by_contra! no
    nlinarith [sq_pos_of_pos positive,mul_nonpos_of_nonneg_of_nonpos dr no]
  let δ := q.prob (D i)
  have hp : 0<δ := by
    by_contra! nonpos
    have zero : δ=0 := le_antisymm nonpos (sum_nonneg (fun _ _ ↦ q.nonneg _))
    have upper : Z i≤δ^2 := (variance_le p _).trans (energy_le p q S signs (u i) (v i) (-1))
    rw [zero] at upper
    linarith
  let g (x : X) := (q.condition (D i) hp).avg (fun y ↦ S x y*S (u i) y)
  let V := variance p g
  have scaling : Z i=δ^2*V := by
    change variance p (response q S (u i) (v i) (-1))=_
    rw [show response q S (u i) (v i) (-1)=(fun x ↦ δ*g x) from
      funext (fun x ↦ (conditioned_response q S (u i) (v i) (-1) hp x).symm)]
    exact variance_scale p δ g
  have vp : 0<V := by rw [scaling] at zp; exact pos_of_mul_pos_right zp (sq_nonneg _)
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
  have raw : m^2≤d*(δ^2*V) := by simpa only [scaling] using big
  have areaBudget : δ^2*V≤8*b*(p.prob A*q.prob C) := by
    have mult := mul_le_mul_of_nonneg_right db (mul_nonneg hp.le vp.le)
    have full := mul_le_mul_of_nonneg_left mass bp
    nlinarith
  have biasBudget : δ^2*V≤2*b^2*(B^2-base^2) := by
    have square : δ^2≤b^2 := by simpa only [sq] using mul_self_le_mul_self hp.le db
    have grow := mul_le_mul_of_nonneg_right square vp.le
    have lift := mul_le_mul_of_nonneg_left gainSq (sq_nonneg b)
    nlinarith
  refine ⟨i,hp,A,e,he,area,?_,?_⟩
  · exact raw.trans ((mul_le_mul_of_nonneg_left areaBudget dr).trans_eq (by ring))
  · exact raw.trans ((mul_le_mul_of_nonneg_left biasBudget dr).trans_eq (by ring))

end
end LogRank.MatchedVarianceRectangle
