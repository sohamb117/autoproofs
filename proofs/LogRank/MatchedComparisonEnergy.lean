import proofs.LogRank.ObservedPairRectangle

/-! The rank of a stationary family of signed row comparisons forces a heavy
physical response even for nonflat sign tables. Pure differences cancel every
constant row response and consequently force variance at interior bias. -/
namespace LogRank.MatchedComparisonEnergy
open Finset Matrix FlatDisagreementMode
open BicliqueProbeBounds (Law)
open scoped Classical
noncomputable section

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

/-- Weighted four-cycle inequality for arbitrary real entries. -/
theorem weighted_gram (p : Law I) (q : Law Y) (E : Matrix I Y ℝ) :
    (p.avg (fun i ↦ q.avg (fun y ↦ (E i y)^2)))^2 ≤
      (E.rank:ℝ)*p.avg (fun i ↦ p.avg (fun j ↦ (q.avg (fun y ↦ E i y*E j y))^2)) := by
  classical
  let A := diagonal (fun i ↦ Real.sqrt (p.weight i))*E*diagonal (fun y ↦ Real.sqrt (q.weight y))
  have entry (i y) : A i y=Real.sqrt (p.weight i)*E i y*Real.sqrt (q.weight y) := by simp [A]
  have unit : ∑ i,∑ y,(A i y)^2=p.avg (fun i ↦ q.avg (fun y ↦ (E i y)^2)) := by
    unfold Law.avg
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [entry,mul_pow,mul_pow,Real.sq_sqrt (p.nonneg _),Real.sq_sqrt (q.nonneg _)]
    ring
  have prod (i j) : (∑ y,A i y*A j y)=Real.sqrt (p.weight i)*Real.sqrt (p.weight j)*
      q.avg (fun y ↦ E i y*E j y) := by
    unfold Law.avg
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [entry,entry,←Real.sq_sqrt (q.nonneg y)]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have fourth : (∑ i,∑ j,(∑ y,A i y*A j y)^2)=
      p.avg (fun i ↦ p.avg (fun j ↦ (q.avg (fun y ↦ E i y*E j y))^2)) := by
    change _=∑ i,p.weight i*∑ j,p.weight j*_
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [prod,mul_pow,mul_pow,Real.sq_sqrt (p.nonneg _),Real.sq_sqrt (p.nonneg _),mul_assoc]
  have B := FourCycleSampling.gram_energy A
  rw [unit,fourth] at B
  have rank : A.rank≤E.rank := (Matrix.rank_mul_le_left (diagonal (fun i ↦ Real.sqrt (p.weight i))*E) _).trans
    (Matrix.rank_mul_le_right _ E)
  exact B.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast rank)
    (p.pos (fun _ ↦ p.pos (fun _ ↦ sq_nonneg _))))

def pairMatrix (S : X→Y→ℝ) (u v : I→X) (s : I→ℝ) : Matrix I Y ℝ :=
  fun i y ↦ (S (u i) y+s i*S (v i) y)/2

/-- The mixture of the two endpoint marginals is the original row law. -/
def stationary (w : Law I) (p : Law X) (u v : I→X) : Prop :=
  ∀ f : X→ℝ,w.avg (fun i ↦ (f (u i)+f (v i))/2)=p.avg f

omit [Fintype X] [Fintype I] in
private theorem mask_eq (S : X→Y→ℝ) (signs : ∀ x y,S x y=1 ∨ S x y= -1)
    (u v : I→X) (s : I→ℝ) (test : ∀ i,s i=1 ∨ s i= -1) (i : I) (y : Y) :
    pairMatrix S u v s i y =
      if y∈fiber S (u i) (v i) (s i) then S (u i) y else 0 := by
  rcases signs (u i) y with hu|hu <;> rcases signs (v i) y with hv|hv <;>
    rcases test i with hs|hs <;> norm_num [pairMatrix,fiber,hu,hv,hs]

private theorem forced_centered (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (s : I→ℝ)
    (test : ∀ i,s i=1 ∨ s i= -1) (coupling : stationary w p u v)
    (c : I→ℝ) (cancel : ∀ i j,(1+s j)*c i=0) :
    (w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (s i))))^2 ≤
      ((pairMatrix S u v s).rank:ℝ)*
        w.avg (fun i ↦ p.avg (fun x ↦ (response q S (u i) (v i) (s i) x-c i)^2)) := by
  let E := pairMatrix S u v s
  let R (i : I) (x : X) := q.avg (fun y ↦ E i y*S x y)
  have drive (i x) : R i x=response q S (u i) (v i) (s i) x := by
    unfold R response
    congr 1; funext y
    rw [show E i y=_ from mask_eq S signs u v s test i y]
    split <;> ring
  have diag (i) : q.avg (fun y ↦ (E i y)^2)=q.prob (fiber S (u i) (v i) (s i)) := by
    change ∑ y,q.weight y*(E i y)^2=_
    simp only [Law.prob,fiber,sum_filter]
    apply sum_congr rfl
    intro y _
    rw [show E i y=_ from mask_eq S signs u v s test i y]
    rcases signs (u i) y with h|h <;> by_cases yes:S (u i) y*S (v i) y=s i <;> simp_all [fiber]
  have mix (i j) : q.avg (fun y ↦ E i y*E j y)=(R i (u j)+s j*R i (v j))/2 := by
    change ∑ y,q.weight y*(E i y*((S (u j) y+s j*S (v j) y)/2))=_
    simp only [R,Law.avg,mul_sum,←sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro y _
    ring
  have compare (i j) : (q.avg (fun y ↦ E i y*E j y))^2≤
      ((R i (u j)-c i)^2+(R i (v j)-c i)^2)/2 := by
    rw [mix]
    have z := cancel i j
    rcases test j with plus|minus
    · rw [plus] at z ⊢
      have e : c i=0 := by linarith
      rw [e]; nlinarith [sq_nonneg (R i (u j)-R i (v j))]
    · rw [minus]; nlinarith [sq_nonneg (R i (u j)+R i (v j)-2*c i)]
  have each (i : I) : w.avg (fun j ↦ (q.avg (fun y ↦ E i y*E j y))^2)≤
      p.avg (fun x ↦ (response q S (u i) (v i) (s i) x-c i)^2) := by
    have h := w.mono (compare i)
    rw [coupling (fun x ↦ (R i x-c i)^2)] at h
    simpa only [drive] using h
  have raw := weighted_gram w q E
  simp_rw [diag] at raw
  exact raw.trans (mul_le_mul_of_nonneg_left (w.mono each) (by positivity))

/-- Rank forces observed response energy in a stationary family of signed comparisons. -/
theorem forced (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (s : I→ℝ)
    (test : ∀ i,s i=1 ∨ s i= -1) (coupling : stationary w p u v) :
    (w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (s i))))^2 ≤
      ((pairMatrix S u v s).rank:ℝ)*w.avg (fun i ↦ energy p q S (u i) (v i) (s i)) := by
  simpa only [sub_zero,energy] using forced_centered w p q S signs u v s test coupling
    (fun _ ↦ 0) (fun _ _ ↦ mul_zero _)

/-- Differences cancel constant row responses and force variance at nonzero interior bias. -/
theorem forced_variance (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (coupling : stationary w p u v) :
    (w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (-1))))^2 ≤
      ((pairMatrix S u v (fun _ ↦ -1)).rank:ℝ)*
        w.avg (fun i ↦ ObservedPairRectangle.variance p (response q S (u i) (v i) (-1))) :=
  forced_centered w p q S signs u v (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) coupling
    (fun i ↦ p.avg (response q S (u i) (v i) (-1))) (fun _ _ ↦ by ring)

/-- If each comparison event has mass at most b and the average mass is m>0,
a physical event yields area at least m²/(8 d b) and absolute sign bias at least
m/(b √(2d)), where d is the comparison-matrix rank. -/
theorem rectangle (w : Law I) (p : Law X) (q : Law Y) (S : X→Y→ℝ)
    (signs : ∀ x y,S x y=1 ∨ S x y= -1) (u v : I→X) (s : I→ℝ)
    (test : ∀ i,s i=1 ∨ s i= -1) (coupling : stationary w p u v)
    (b : ℝ) (cap : ∀ i,q.prob (fiber S (u i) (v i) (s i))≤b)
    (positive : 0<w.avg (fun i ↦ q.prob (fiber S (u i) (v i) (s i)))) :
    ∃ i : I,∃ A : Finset X,∃ e : ℝ,(e=1 ∨ e= -1) ∧
      let C := (fiber S (u i) (v i) (s i)).filter (fun y ↦ S (u i) y=e)
      let m := w.avg (fun j ↦ q.prob (fiber S (u j) (v j) (s j)))
      let d : ℝ := (pairMatrix S u v s).rank
      0<p.prob A*q.prob C ∧ m^2≤8*d*b*(p.prob A*q.prob C) ∧
        m^2≤2*d*b^2*(ObservedPairRectangle.bias p q S A C)^2 := by
  classical
  let m := w.avg (fun j ↦ q.prob (fiber S (u j) (v j) (s j)))
  let d : ℝ := (pairMatrix S u v s).rank
  let E (i : I) := energy p q S (u i) (v i) (s i)
  have inh : Nonempty I := by
    by_contra! empty
    letI : IsEmpty I := ⟨fun i ↦ empty ⟨i⟩⟩
    have h := w.total
    simp at h
  obtain ⟨i,_,maxi⟩ := exists_max_image (univ : Finset I) E univ_nonempty
  have avg := w.mono (fun j ↦ maxi j (mem_univ _))
  rw [w.const] at avg
  have rankpos : 0≤d := Nat.cast_nonneg _
  have big : m^2≤d*E i := (forced w p q S signs u v s test coupling).trans (mul_le_mul_of_nonneg_left avg rankpos)
  have ep : 0<E i := by by_contra! h; nlinarith [sq_pos_of_pos positive,mul_nonpos_of_nonneg_of_nonpos rankpos h]
  let D := fiber S (u i) (v i) (s i)
  let δ := q.prob D
  have masspos : 0<δ := by
    by_contra! h
    have zero : δ=0 := le_antisymm h (sum_nonneg (fun _ _ ↦ q.nonneg _))
    have upper : E i≤δ^2 := energy_le p q S signs (u i) (v i) (s i)
    rw [zero] at upper
    linarith
  let γ := ObservedPairRectangle.quotient p q S (u i) (v i) (s i)
  have recover : γ*δ=E i := div_mul_cancel₀ _ masspos.ne'
  have gp : 0≤γ := div_nonneg ep.le masspos.le
  obtain ⟨A,e,hs,hpos,harea,hgain⟩ := ObservedPairRectangle.rectangle p q S signs (u i) (v i) (s i) masspos
  change γ/8≤_ at harea
  change Real.sqrt (γ/(2*δ))≤_ at hgain
  have δb : δ≤b := cap i
  have scaleArea := mul_le_mul_of_nonneg_right harea (mul_nonneg rankpos (masspos.le.trans δb))
  have improve : E i≤γ*b := by rw [←recover]; exact mul_le_mul_of_nonneg_left δb gp
  have area : m^2≤8*d*b*(p.prob A*q.prob (D.filter (fun y ↦ S (u i) y=e))) := by
    calc m^2≤d*(γ*b) := big.trans (mul_le_mul_of_nonneg_left improve rankpos)
         _ ≤ _ := by linarith
  have rad : 0≤γ/(2*δ) := by positivity
  have sqgain := mul_self_le_mul_self (Real.sqrt_nonneg _) hgain
  rw [←sq,Real.sq_sqrt rad,←sq] at sqgain
  have lower := (div_le_iff₀ (by positivity : 0<2*δ)).mp sqgain
  have bound : γ*δ ≤ 2*b^2*(ObservedPairRectangle.bias p q S A (D.filter (fun y ↦ S (u i) y=e)))^2 := by
    have h := mul_le_mul_of_nonneg_right lower masspos.le
    have scale := mul_le_mul_of_nonneg_right (mul_self_le_mul_self masspos.le δb)
      (sq_nonneg (ObservedPairRectangle.bias p q S A (D.filter (fun y ↦ S (u i) y=e))))
    change γ≤_ at lower
    nlinarith
  refine ⟨i,A,e,hs,hpos,area,?_⟩
  change m^2≤2*d*b^2*_
  rw [←recover] at big
  exact big.trans ((mul_le_mul_of_nonneg_left bound rankpos).trans_eq (by ring))

end
end LogRank.MatchedComparisonEnergy
