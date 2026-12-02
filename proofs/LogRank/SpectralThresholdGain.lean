import proofs.LogRank.BicliqueProbeBounds

/-! Threshold rounding and weighted density optimizers in finite tables.

An actual rectangle maximizing density times mass^(1−α) exists for each
positive-density [0,1]-valued table. In the conditional product law on
that rectangle, its positive-weight physical rows and columns have mean
at least αd, where d is the conditional density. For a doubly centered
singular mode of value σ and any 0 ≤ b < σ − (1−α)d, a subrectangle of
relative mass at least σ²(σ − (1−α)d − b)/4 has density greater than d+b.
The same objective bounds the cost of this gain in mode_ceiling.

The proof decomposes a squared difference exactly over the finitely
many distinct score thresholds. Physical singular-vector response
equations imply the envelope 1/σ without boundedness assumptions on
the entries of the doubly centered matrix. -/

namespace LogRank.SpectralThresholdGain
open Finset BicliqueProbeBounds
noncomputable section

private theorem threshold_weights (S : Finset ℝ) (l h : ℝ) (lh : l≤h)
    (bounds : ∀ t∈S,l≤t ∧ t≤h) :
    ∃ w : ℝ→ℝ,(∀ t∈S,0≤w t) ∧ (∑ t∈S,w t)≤h-l ∧
      ∀ x∈S,(∑ t∈S,if t≤x then w t else 0)=x-l := by
  classical
  induction S using induction_on_max generalizing h with
  | h0 => exact ⟨0,by simp,by simp [lh],by simp⟩
  | step a S last ih =>
    have ha := bounds a (mem_insert_self ..)
    have out : a∉S := fun e ↦ (lt_irrefl a) (last a e)
    obtain ⟨w,pos,small,cdf⟩ := ih a ha.1 (fun t ht ↦ ⟨(bounds t (mem_insert_of_mem ht)).1,(last t ht).le⟩)
    let v (t : ℝ) := if t=a then a-l-∑ i∈S,w i else w t
    have old (t : ℝ) (ht : t∈S) : v t=w t := if_neg (last t ht).ne
    have sumOld : ∑ t∈S,v t=∑ t∈S,w t := sum_congr rfl old
    refine ⟨v,?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simpa [v] using sub_nonneg.mpr small
      · rw [old t ht]; exact pos t ht
    · rw [sum_insert out,sumOld]
      simp [v]
      linarith
    · intro x hx
      rw [sum_insert out]
      rcases mem_insert.mp hx with eqn|inside
      · subst x
        have whole : (∑ t∈S,if t≤a then v t else 0)=∑ t∈S,w t :=
          sum_congr rfl (fun t ht ↦ (if_pos (last t ht).le).trans (old t ht))
        rw [whole]
        simp [v]
      · rw [if_neg (not_le.mpr (last x inside)),zero_add,←cdf x inside]
        apply sum_congr rfl
        intro t ht
        rw [old t ht]

private def gate (t a b : ℝ) : ℝ := if b<t ∧ t≤a then 1 else 0

private theorem square (S : Finset ℝ) (w : ℝ→ℝ) (l : ℝ)
    (cdf : ∀ x∈S,(∑ t∈S,if t≤x then w t else 0)=x-l) (a b : ℝ) (ha:a∈S) (hb:b∈S) :
    (a-b)^2=∑ i∈S,∑ j∈S,w i*w j*(gate i a b*gate j a b+gate i b a*gate j b a) := by
  have up (p q : ℝ) (hp:p∈S) (hq:q∈S) (le:q≤p) :
      (∑ i∈S,w i*gate i p q)=p-q := by
    calc _ = ∑ i∈S,((if i≤p then w i else 0)-(if i≤q then w i else 0)) := by
            apply sum_congr rfl
            intro i _
            by_cases hi:i≤q
            · simp [gate,hi,hi.trans le,not_lt_of_ge hi]
            · by_cases h:i≤p <;> simp [gate,hi,h,lt_of_not_ge hi]
         _ = _ := by rw [sum_sub_distrib,cdf p hp,cdf q hq]; ring
  have down (p q : ℝ) (le:p≤q) : (∑ i∈S,w i*gate i p q)=0 := by
    apply sum_eq_zero
    intro i _
    have no : ¬(q < i ∧ i≤p) := fun h ↦ (not_lt_of_ge (h.2.trans le)) h.1
    simp [gate,no]
  have expand (p q : ℝ) :
      (∑ i∈S,w i*gate i p q)^2=∑ i∈S,∑ j∈S,(w i*gate i p q)*(w j*gate j p q) := by
    rw [pow_two,sum_mul_sum]
  have id : (a-b)^2=(∑ i∈S,w i*gate i a b)^2+(∑ i∈S,w i*gate i b a)^2 := by
    rcases le_total a b with le|le
    · rw [down a b le,up b a hb ha le]; ring
    · rw [down b a le,up a b ha hb le]; ring
  rw [id,expand,expand,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun _ _ ↦ by ring)

variable {X Y : Type*} [Fintype X] [Fintype Y]

private def evaluate (D : X→Y→ℝ) : (X→Y→ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x,∑ y,D x y*f x y
  map_add' f g := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply,smul_eq_mul, mul_left_comm _ c, RingHom.id_apply, mul_sum]

def rect (D : X→Y→ℝ) (A : Finset X) (B : Finset Y) := ∑ x∈A,∑ y∈B,D x y

/-- Finite opposite-threshold rounding. For any real matrix D, some
rectangle captures at least the square-weighted score divided by 8L². -/
theorem rounding (D : X→Y→ℝ) (u : X→ℝ) (v : Y→ℝ) (L : ℝ) (lpos : 0≤L)
    (ub : ∀ x,|u x|≤L) (vb : ∀ y,|v y|≤L) :
    ∃ A : Finset X,∃ B : Finset Y,
      (∑ x,∑ y,D x y*(u x-v y)^2)≤8*L^2*rect D A B := by
  classical
  let S := univ.image u ∪ univ.image v
  have uh (x : X) : u x∈S := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have vh (y : Y) : v y∈S := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have bounds (z : ℝ) (hz : z∈S) : -L≤z ∧ z≤L := by
    rcases mem_union.mp hz with hu|hv
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact abs_le.mp (ub x)
    · obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact abs_le.mp (vb y)
  obtain ⟨w,wp,ws,cdf⟩ := threshold_weights S (-L) L (by linarith) bounds
  obtain ⟨⟨A,B⟩,_,best⟩ := exists_max_image (univ : Finset (Finset X×Finset Y))
    (fun z ↦ rect D z.1 z.2) univ_nonempty
  let d := rect D A B
  have good (P : Finset X) (Q : Finset Y) : rect D P Q≤d := best (P,Q) (mem_univ _)
  have dp : 0≤d := by simpa [rect] using good ∅ ∅
  let R (i j : ℝ) : X→Y→ℝ := fun x y ↦ gate i (u x) (v y)*gate j (u x) (v y)
  let T (i j : ℝ) : X→Y→ℝ := fun x y ↦ gate i (v y) (u x)*gate j (v y) (u x)
  have sumEq : (fun x y ↦ (u x-v y)^2) = ∑ i∈S,∑ j∈S,(w i*w j) • (R i j+T i j) := by
    funext x y
    simpa only [sum_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,R,T] using square S w (-L) cdf _ _ (uh x) (vh y)
  have eR (i j : ℝ) : evaluate D (R i j)≤d := by
    apply le_trans _ (good (univ.filter (fun x ↦ i≤u x ∧ j≤u x)) (univ.filter (fun y ↦ v y < i ∧ v y < j)))
    simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,rect,sum_filter]
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    by_cases xi:i≤u x <;> by_cases xj:j≤u x <;>
      simp [R,gate,xi,xj,mul_ite,ite_and,Finset.sum_ite_irrel]
    apply sum_congr rfl
    intro y _
    by_cases yi:v y < i <;> by_cases yj:v y < j <;> simp [yi,yj]
  have eT (i j : ℝ) : evaluate D (T i j)≤d := by
    apply le_trans _ (good (univ.filter (fun x ↦ u x < i ∧ u x < j)) (univ.filter (fun y ↦ i≤v y ∧ j≤v y)))
    simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,rect,sum_filter]
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    by_cases xi:u x < i <;> by_cases xj:u x < j <;>
      simp [T,gate,xi,xj,mul_ite,ite_and,Finset.sum_ite_irrel]
    apply sum_congr rfl
    intro y _
    by_cases yi:i≤v y <;> by_cases yj:j≤v y <;> simp [yi,yj]
  refine ⟨A,B,?_⟩
  change evaluate D (fun x y ↦ (u x-v y)^2)≤8*L^2*d
  rw [sumEq]
  simp only [map_sum,map_smul,map_add,smul_eq_mul]
  calc _ ≤ ∑ i∈S,∑ j∈S,w i*w j*(d+d) := sum_le_sum (fun i hi ↦ sum_le_sum (fun j hj ↦
             mul_le_mul_of_nonneg_left (add_le_add (eR i j) (eT i j)) (mul_nonneg (wp i hi) (wp j hj))))
       _ = (∑ i∈S,w i)^2*(d+d) := by
         simp only [pow_two,sum_mul_sum,mul_sum,sum_mul]
         exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))
       _ ≤ _ := by
         have sq := mul_self_le_mul_self (sum_nonneg wp) ws
         nlinarith [mul_nonneg (sub_nonneg.mpr sq) dp]

def mean (p : Law X) (q : Law Y) := evaluate (fun x y ↦ p.weight x*q.weight y)

theorem independent (p : Law X) (q : Law Y) (u : X→ℝ) (v : Y→ℝ) :
    mean p q (fun x y ↦ u x*v y)=p.avg u*q.avg v := by
  unfold mean evaluate Law.avg
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl (fun _ _ ↦ by ring)

theorem iterated (p : Law X) (q : Law Y) (F : X→Y→ℝ) :
    mean p q F=p.avg (fun x ↦ q.avg (F x)) := by
  unfold mean evaluate Law.avg
  simp_rw [mul_sum]
  exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))

private theorem margin {I J : Type*} [Fintype I] [Fintype J] (μ : Law I) (ν : Law J) (D : I→J→ℝ) {a : ℝ}
      (s : I→ℝ) (norm : μ.avg (fun x ↦ (s x)^2)=1) (bound : ∀ x,0<μ.weight x → -a≤ν.avg (D x)) :
      -a≤mean μ ν (fun x y ↦ (s x)^2*D x y) := by
    rw [iterated]
    simp only [Law.scale]
    calc -a = μ.avg (fun x ↦ -a*(s x)^2) := by rw [Law.scale,norm,mul_one]
         _ ≤ _ := by
           apply sum_le_sum
           intro x _
           rcases (μ.nonneg x).eq_or_lt with zero|positive
           · simp [←zero]
           · exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (bound x positive) (sq_nonneg _)).trans_eq (mul_comm _ _)) (μ.nonneg x)

/-- Positive density gain from a centered unit cross-correlation. A
one-sided lower bound on both physical margins pays for their drift.
Taking B with the reverse sign gives the opposite gain. -/
theorem drift_rounding (p : Law X) (q : Law Y) (B : X→Y→ℝ) (u : X→ℝ) (v : Y→ℝ)
    (L σ a b : ℝ) (Lp : 0≤L) (ub : ∀ x,|u x|≤L) (vb : ∀ y,|v y|≤L)
    (uc : p.avg u=0) (vc : q.avg v=0)
    (un : p.avg (fun x ↦ (u x)^2)=1) (vn : q.avg (fun y ↦ (v y)^2)=1)
    (dot : mean p q (fun x y ↦ B x y*u x*v y)=σ)
    (rows : ∀ x,0<p.weight x → -a≤q.avg (B x)) (cols : ∀ y,0<q.weight y → -a≤p.avg (fun x ↦ B x y)) :
    ∃ A : Finset X,∃ C : Finset Y,2*(σ-a-b)≤
      8*L^2*rect (fun x y ↦ p.weight x*q.weight y*(B x y-b)) A C := by
  let E := mean p q
  have row := margin p q B u un rows
  have col := margin q p (fun y x ↦ B x y) v vn cols
  have colSwap : mean q p (fun y x ↦ (v y)^2*B x y)=E (fun x y ↦ (v y)^2*B x y) := by
    change mean q p _=mean p q _
    rw [iterated,iterated]
    exact Law.swap ..
  rw [colSwap] at col
  have sumsq : E (fun x y ↦ (u x+v y)^2)=2 := by
    have eqn : (fun x y ↦ (u x+v y)^2) = (fun x (_ : Y) ↦ (u x)^2*(1:ℝ))+
        (fun (_ : X) y ↦ (1:ℝ)*(v y)^2)+(2:ℝ) • (fun x y ↦ u x*v y) := by
      funext x y; change _ = _+_+2*(u x*v y); ring
    rw [eqn,map_add,map_add,map_smul]
    simp only [E,independent,Law.const,un,vn,uc,vc,smul_eq_mul]
    norm_num
  have eqn : (fun x y ↦ (B x y-b)*(u x+v y)^2) =
      (fun x y ↦ (u x)^2*B x y)+(fun x y ↦ (v y)^2*B x y)+
      (2:ℝ) • (fun x y ↦ B x y*u x*v y)-b • (fun x y ↦ (u x+v y)^2) := by
    funext x y
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have lower : 2*(σ-a-b)≤E (fun x y ↦ (B x y-b)*(u x+v y)^2) := by
    rw [eqn,map_sub,map_add,map_add,map_smul,map_smul,sumsq]
    change 2*(σ-a-b) ≤ mean p q (fun x y ↦ (u x)^2*B x y)+E (fun x y ↦ (v y)^2*B x y)+
      2*(mean p q (fun x y ↦ B x y*u x*v y))-b*2
    rw [dot]
    linarith
  obtain ⟨P,Q,h⟩ := rounding (fun x y ↦ p.weight x*q.weight y*(B x y-b)) u (fun y ↦ -v y) L Lp ub
    (fun y ↦ by simpa only [abs_neg] using vb y)
  refine ⟨P,Q,lower.trans_eq ?_ |>.trans h⟩
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [sub_neg_eq_add,mul_assoc]


/-- With the usual singular-vector envelope 1/σ, a positive-density
target b below σ−a has both a mass guarantee and a strict gain. -/
theorem spectral_gain (p : Law X) (q : Law Y) (B : X→Y→ℝ) (u : X→ℝ) (v : Y→ℝ)
    (σ a b : ℝ) (sp : 0<σ) (bp : 0≤b) (gain : b<σ-a) (cap : ∀ x y,B x y≤1)
    (ub : ∀ x,|u x|≤1/σ) (vb : ∀ y,|v y|≤1/σ)
    (uc : p.avg u=0) (vc : q.avg v=0)
    (un : p.avg (fun x ↦ (u x)^2)=1) (vn : q.avg (fun y ↦ (v y)^2)=1)
    (dot : mean p q (fun x y ↦ B x y*u x*v y)=σ)
    (rows : ∀ x,0<p.weight x → -a≤q.avg (B x)) (cols : ∀ y,0<q.weight y → -a≤p.avg (fun x ↦ B x y)) :
    ∃ A : Finset X,∃ C : Finset Y,let mass := p.prob A*q.prob C
      let charge := rect (fun x y ↦ p.weight x*q.weight y*B x y) A C
      σ^2*(σ-a-b)/4 ≤ mass ∧ b*mass<charge ∧ σ^2*(σ-a-b)/4≤charge-b*mass := by
  obtain ⟨A,C,score⟩ := drift_rounding p q B u v (1/σ) σ a b (by positivity) ub vb uc vc un vn dot rows cols
  let mass := p.prob A*q.prob C
  let charge := rect (fun x y ↦ p.weight x*q.weight y*B x y) A C
  have factor : rect (fun x y ↦ p.weight x*q.weight y*(B x y-b)) A C=charge-b*mass := by
    simp only [rect,charge,mass,Law.prob,mul_sub,sum_sub_distrib,sum_mul_sum,mul_sum]
    congr 1
    rw [sum_comm]
    simp_rw [sum_mul,mul_sum]
    exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))
  rw [factor] at score
  have surplus : σ^2*(σ-a-b)/4≤charge-b*mass := by
    have h := (mul_le_mul_of_nonneg_right score (sq_nonneg σ))
    rw [show 8*(1/σ)^2*(charge-b*mass)*σ^2=8*(charge-b*mass) by field_simp] at h
    linarith
  have ct : charge≤mass := by
    unfold charge rect mass Law.prob
    rw [sum_mul_sum]
    exact sum_le_sum (fun x _ ↦ sum_le_sum (fun y _ ↦
      (mul_le_mul_of_nonneg_left (cap x y) (mul_nonneg (p.nonneg _) (q.nonneg _))).trans_eq (mul_one _)))
  have mp : 0≤mass := mul_nonneg (sum_nonneg (fun x _ ↦ p.nonneg x)) (sum_nonneg (fun y _ ↦ q.nonneg y))
  have hgap := sub_pos.mpr gain
  have sg : 0<σ^2*(σ-a-b)/4 := by positivity
  have density : b*mass<charge := by linarith
  exact ⟨A,C,surplus.trans ((sub_le_self _ (mul_nonneg bp mp)).trans ct),density,surplus⟩


/-- The envelope on the product law normalized to a maximizing
rectangle. Setting α=1−1/k means maximizing density times mass^(1/k). -/
def Envelope (p : Law X) (q : Law Y) (M : X→Y→ℝ) (α d : ℝ) :=
  ∀ A : Finset X,∀ C : Finset Y,rect (fun x y ↦ p.weight x*q.weight y*M x y) A C ≤
    d*(p.prob A*q.prob C)^α

private theorem floor_of_deletion {I : Type*} [Fintype I] (p : Law I) (f : I→ℝ) (α d : ℝ)
    (ha : 0≤α) (h1 : α≤1) (hd : 0≤d) (total : p.avg f=d)
    (cap : ∀ A : Finset I,(∑ x∈A,p.weight x*f x)≤d*(p.prob A)^α)
    (x : I) (live : 0<p.weight x) : α*d≤f x := by
  classical
  let A := univ.erase x
  have mass : p.prob A=1-p.weight x := by
    have h := sum_erase_add _ p.weight (mem_univ x)
    rw [p.total] at h
    exact eq_sub_of_add_eq h
  have edge : ∑ z∈A,p.weight z*f z=d-p.weight x*f x := by
    have h := sum_erase_add _ (fun z ↦ p.weight z*f z) (mem_univ x)
    change _ + _=p.avg f at h
    rw [total] at h
    exact eq_sub_of_add_eq h
  have m0 : 0≤1-p.weight x := mass ▸ sum_nonneg (fun z _ ↦ p.nonneg z)
  have amgm := Real.geom_mean_le_arith_mean2_weighted ha (sub_nonneg.mpr h1) m0
    (zero_le_one : (0:ℝ)≤1) (by ring : α+(1-α)=1)
  rw [Real.one_rpow,mul_one,mul_one] at amgm
  have top := cap A
  rw [mass,edge] at top
  have gain := top.trans (mul_le_mul_of_nonneg_left amgm hd)
  apply le_of_mul_le_mul_left (a:=p.weight x) _ live
  linarith

private theorem prob_univ (p : Law X) : p.prob univ=1 := p.total

private theorem rows_of_envelope (p : Law X) (q : Law Y) (M : X→Y→ℝ) (α d : ℝ)
    (ha : 0≤α) (h1 : α≤1) (hd : 0≤d) (total : mean p q M=d) (opt : Envelope p q M α d)
    (x : X) (live : 0<p.weight x) : α*d ≤ q.avg (M x) := by
  apply floor_of_deletion p (fun x ↦ q.avg (M x)) α d ha h1 hd ((iterated p q M).symm.trans total) _ x live
  intro A
  have h := opt A univ
  rw [prob_univ,mul_one] at h
  apply le_trans _ h
  apply le_of_eq
  unfold rect Law.avg
  simp_rw [mul_sum]
  exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))

omit [Fintype X] [Fintype Y] in
private theorem swap_rect (D : X→Y→ℝ) (A : Finset X) (C : Finset Y) :
    rect D A C=rect (fun y x ↦ D x y) C A := sum_comm

/-- Each physical row and column of positive conditional weight has
relative positive density at least αd. This needs only deletion of one
actual input label. -/
theorem optimizer_margins (p : Law X) (q : Law Y) (M : X→Y→ℝ) (α d : ℝ)
    (ha : 0≤α) (h1 : α≤1) (hd : 0≤d) (total : mean p q M=d) (opt : Envelope p q M α d) :
    (∀ x,0<p.weight x→α*d≤q.avg (M x)) ∧ (∀ y,0<q.weight y→α*d≤p.avg (fun x ↦ M x y)) := by
  refine ⟨rows_of_envelope p q M α d ha h1 hd total opt,?_⟩
  apply rows_of_envelope q p (fun y x ↦ M x y) α d ha h1 hd
  · rw [iterated,Law.swap,←iterated]
    exact total
  · intro C A
    rw [swap_rect,mul_comm (q.prob C)]
    simpa only [mul_comm (q.weight _) (p.weight _)] using opt A C

private theorem shift_avg (p : Law X) (f : X→ℝ) (d : ℝ) : p.avg (fun x ↦ f x-d)=p.avg f-d := by
  simp only [Law.avg,mul_sub,sum_sub_distrib,←sum_mul,p.total,one_mul]

/-- On an optimized rectangle, the one-sided spectral certificate
automatically pays drift (1−α)d. All masses here are relative to the
current rectangle. -/
theorem optimizer_gain (p : Law X) (q : Law Y) (M : X→Y→ℝ) (α d : ℝ)
    (ha : 0≤α) (h1 : α≤1) (hd : 0≤d) (bounded : ∀ x y,M x y≤1)
    (total : mean p q M=d) (opt : Envelope p q M α d)
    (u : X→ℝ) (v : Y→ℝ) (σ b : ℝ) (sp : 0<σ) (bp : 0≤b) (gain : b<σ-(1-α)*d)
    (ub : ∀ x,|u x|≤1/σ) (vb : ∀ y,|v y|≤1/σ)
    (uc : p.avg u=0) (vc : q.avg v=0)
    (un : p.avg (fun x ↦ (u x)^2)=1) (vn : q.avg (fun y ↦ (v y)^2)=1)
    (dot : mean p q (fun x y ↦ (M x y-d)*u x*v y)=σ) :
    ∃ A : Finset X,∃ C : Finset Y,let mass := p.prob A*q.prob C
      σ^2*(σ-(1-α)*d-b)/4 ≤ mass ∧
      b*mass<rect (fun x y ↦ p.weight x*q.weight y*(M x y-d)) A C := by
  obtain ⟨row,col⟩ := optimizer_margins p q M α d ha h1 hd total opt
  obtain ⟨A,C,thick,dense,_⟩ := spectral_gain p q (fun x y ↦ M x y-d) u v σ ((1-α)*d) b sp bp gain
    (fun x y ↦ (sub_le_self _ hd).trans (bounded x y)) ub vb uc vc un vn dot
    (fun x positive ↦ by rw [shift_avg]; linarith [row x positive]) (fun y positive ↦ by
      rw [shift_avg]; linarith [col y positive])
  exact ⟨A,C,thick,dense⟩

open scoped Classical

/-- Product-probability weighted sum of the entries of the rectangle. -/
def edgeMass (p : Law X) (q : Law Y) (M : X→Y→ℝ) :=
  rect (fun x y ↦ p.weight x*q.weight y*M x y)

private theorem condition_prob (p : Law X) (A : Finset X) (ha : 0<p.prob A) (U : Finset X) :
    (p.condition A ha).prob U=p.prob (U∩A)/p.prob A := by
  classical
  simp [Law.prob,Law.condition,←sum_div,←sum_filter,Finset.filter_mem_eq_inter]

private theorem condition_edges (p : Law X) (q : Law Y) (M : X→Y→ℝ) (A : Finset X) (C : Finset Y)
    (ha : 0<p.prob A) (hc : 0<q.prob C) (U : Finset X) (V : Finset Y) :
    edgeMass (p.condition A ha) (q.condition C hc) M U V =
    edgeMass p q M (U∩A) (V∩C)/(p.prob A*q.prob C) := by
  classical
  have factor (x : X) (y : Y) :
      (p.condition A ha).weight x*(q.condition C hc).weight y*M x y=
      (if x∈A then (if y∈C then p.weight x*q.weight y*M x y else 0) else 0)/(p.prob A*q.prob C) := by
    by_cases ax:x∈A <;> by_cases cy:y∈C <;> simp [Law.condition,ax,cy]
    ring
  unfold edgeMass rect
  simp_rw [factor,←sum_div]
  congr 1
  rw [←Finset.filter_mem_eq_inter,←Finset.filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hit:x∈A <;> simp [hit,←sum_filter,Finset.filter_mem_eq_inter]

/-- An actual maximizing rectangle exists inside every positive-density
bounded table. Conditional on its two sides, the full rectangle attains
the optimum and hence obeys the normalized envelope. -/
theorem exists_optimizer (p : Law X) (q : Law Y) (M : X→Y→ℝ)
    (nonneg : ∀ x y,0≤M x y) (bounded : ∀ x y,M x y≤1) (positive : 0<mean p q M)
    (α : ℝ) :
    ∃ A : Finset X,∃ C : Finset Y,∃ hp : 0<p.prob A,∃ hq : 0<q.prob C,
      let P := p.condition A hp
      let Q := q.condition C hq
      0<mean P Q M ∧ Envelope P Q M α (mean P Q M) ∧
      ∀ U V,edgeMass p q M U V/(p.prob U*q.prob V)^α≤edgeMass p q M A C/(p.prob A*q.prob C)^α := by
  classical
  let E := edgeMass p q M
  let mass (U : Finset X) (V : Finset Y) := p.prob U*q.prob V
  have pn (U : Finset X) : 0≤p.prob U := sum_nonneg (fun x _ ↦ p.nonneg _)
  have qn (V : Finset Y) : 0≤q.prob V := sum_nonneg (fun y _ ↦ q.nonneg _)
  have mn (U : Finset X) (V : Finset Y) : 0≤mass U V := mul_nonneg (pn U) (qn V)
  have en (U : Finset X) (V : Finset Y) : 0≤E U V := sum_nonneg (fun x _ ↦ sum_nonneg
    (fun y _ ↦ mul_nonneg (mul_nonneg (p.nonneg _) (q.nonneg _)) (nonneg x y)))
  have em (U : Finset X) (V : Finset Y) : E U V≤mass U V := by
    unfold mass Law.prob
    rw [sum_mul_sum]
    exact sum_le_sum (fun x _ ↦ sum_le_sum (fun y _ ↦
      (mul_le_mul_of_nonneg_left (bounded x y) (mul_nonneg (p.nonneg _) (q.nonneg _))).trans_eq (mul_one _)))
  let score (z : Finset X×Finset Y) := E z.1 z.2/(mass z.1 z.2)^α
  obtain ⟨⟨A,C⟩,_,best⟩ := exists_max_image univ score univ_nonempty
  have orig : 0<score (A,C) := by
    apply lt_of_lt_of_le _ (best (univ,univ) (mem_univ _))
    simpa [score,mass,prob_univ] using positive
  have ePos : 0<E A C := by
    by_contra! h
    have z := le_antisymm h (en A C)
    simp [score,z] at orig
  have live := ePos.trans_le (em A C)
  have ap : 0<p.prob A := pos_of_mul_pos_left live (qn C)
  have cp : 0<q.prob C := pos_of_mul_pos_right live (pn A)
  have env (U : Finset X) (V : Finset Y) : E U V≤score (A,C)*(mass U V)^α := by
    by_cases h:0<mass U V
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos h _)).mp (best (U,V) (mem_univ _))
    · have z := le_antisymm (le_of_not_gt h) (mn U V)
      exact (by simpa [z] using em U V : E U V≤0).trans
        (mul_nonneg orig.le (Real.rpow_nonneg (mn U V) _))
  let P := p.condition A ap
  let Q := q.condition C cp
  have eqn : mean P Q M=E A C/mass A C := by
    change edgeMass P Q M univ univ=_
    simpa [P,Q,E,mass] using condition_edges p q M A C ap cp univ univ
  refine ⟨A,C,ap,cp,eqn ▸ div_pos ePos live,?_,fun U V ↦ best (U,V) (mem_univ _)⟩
  intro U V
  change edgeMass P Q M U V≤(mean P Q M)*(P.prob U*Q.prob V)^α
  rw [eqn,condition_edges p q M A C ap cp,condition_prob p A ap,condition_prob q C cp,div_mul_div_comm]
  change E (U∩A) (V∩C)/mass A C≤E A C/mass A C*(mass (U∩A) (V∩C)/mass A C)^α
  rw [Real.div_rpow (mn (U∩A) (V∩C)) live.le]
  apply (div_le_iff₀ live).mpr
  calc _ ≤ score (A,C)*(mass (U∩A) (V∩C))^α := env _ _
       _ = _ := by dsimp [score]; field_simp; ring


/-- One half of the weighted, doubly centered singular-vector equations,
stated using physical entries of the original table. -/
def Response (p : Law X) (q : Law Y) (M : X→Y→ℝ) (u : X→ℝ) (v : Y→ℝ) (σ : ℝ) :=
  ∀ x,σ*u x=q.avg (fun y ↦ M x y*v y)-p.avg (fun z ↦ q.avg (fun y ↦ M z y*v y))

/-- Normalized physical singular responses have envelope 1/σ, including
at an interior optimum with varying margins. -/
theorem response_envelope (p : Law X) (q : Law Y) (M : X→Y→ℝ) (u : X→ℝ) (v : Y→ℝ)
    (σ : ℝ) (pos : 0<σ) (lo : ∀ x y,0≤M x y) (hi : ∀ x y,M x y≤1)
    (zero : q.avg v=0) (unit : q.avg (fun y ↦ (v y)^2)=1)
    (res : Response p q M u v σ) (x : X) : |u x|≤1/σ := by
  let g (z : X) := q.avg (fun y ↦ M z y*v y)
  have l1 : q.avg (fun y ↦ |v y|) ≤ 1 := by
    have j := (convexOn_pow (𝕜:=ℝ) 2).map_sum_le (fun y _ ↦ q.nonneg y) q.total
      (fun y _ ↦ abs_nonneg (v y))
    change (q.avg (fun y ↦ |v y|))^2 ≤ q.avg (fun y ↦ |v y|^2) at j
    simp only [sq_abs,unit] at j
    nlinarith [sq_nonneg (q.avg (fun y ↦ |v y|)-1)]
  have scaled (z : X) : 2*g z=q.avg (fun y ↦ (2*M z y-1)*v y) := by
    calc _ = 2*g z-q.avg v := by rw [zero,sub_zero]
         _ = _ := by
           unfold g Law.avg
           rw [mul_sum,←sum_sub_distrib]
           exact sum_congr rfl (fun _ _ ↦ by ring)
  have half (z : X) : |g z|≤1/2 := by
    have b (y : Y) : |(2*M z y-1)*v y|≤|v y| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [lo z y],by linarith [hi z y]⟩) (abs_nonneg _)).trans_eq (one_mul _)
    have h := abs_sum_le_sum_abs (fun y ↦ q.weight y*((2*M z y-1)*v y)) univ
    simp only [abs_mul,abs_of_nonneg (q.nonneg _)] at h
    have bp := q.mono (fun y ↦ b y)
    change (∑ y,q.weight y*|(2*M z y-1)*v y|)≤q.avg (fun y ↦ |v y|) at bp
    simp_rw [abs_mul] at bp
    have rescale : |2*g z|≤1 := (congrArg abs (scaled z)).le.trans (h.trans (bp.trans l1))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at rescale
    linarith
  have low : -(1/2)≤p.avg g := (p.const (-(1/2))).symm.le.trans (p.mono (fun z ↦ (abs_le.mp (half z)).1))
  have high : p.avg g≤1/2 := (p.mono (fun z ↦ (abs_le.mp (half z)).2)).trans_eq (p.const (1/2))
  have bound : |σ*u x|≤1 := by
    rw [res x]
    change |g x-p.avg g|≤1
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (half x)).1,(abs_le.mp (half x)).2]
  rw [abs_mul,abs_of_pos pos] at bound
  exact (le_div_iff₀ pos).mpr (by linarith [mul_comm σ |u x|])

/-- The physical singular equation identifies its centered bilinear
correlation. Only the row equation is needed for this identity. -/
theorem response_dot (p : Law X) (q : Law Y) (M : X→Y→ℝ) (u : X→ℝ) (v : Y→ℝ)
    (σ d : ℝ) (uc : p.avg u=0) (vc : q.avg v=0) (un : p.avg (fun x ↦ (u x)^2)=1)
    (res : Response p q M u v σ) :
    mean p q (fun x y ↦ (M x y-d)*u x*v y)=σ := by
  let h (x : X) := q.avg (fun y ↦ M x y*v y)
  have localEq (x : X) : q.avg (fun y ↦ (M x y-d)*u x*v y)=u x*h x := by
    have eqn : (fun y ↦ (M x y-d)*u x*v y)=(fun y ↦ u x*(M x y*v y)-(u x*d)*v y) := by
      funext; ring
    rw [eqn]
    unfold Law.avg
    simp only [mul_sub,sum_sub_distrib,mul_left_comm _ (u x*d),←mul_sum]
    change (∑ y,q.weight y*(u x*(M x y*v y)))-(u x*d)*q.avg v=_
    rw [vc,mul_zero,sub_zero]
    exact q.scale _ _
  have rep (x : X) : h x=σ*u x+p.avg h := by
    have t := res x
    change σ*u x=h x-p.avg h at t
    linarith
  rw [iterated]
  simp_rw [localEq,rep]
  have algebra (x : X) : u x*(σ*u x+p.avg h)=σ*(u x)^2+p.avg h*u x := by ring
  simp_rw [algebra]
  change (∑ x,p.weight x*(σ*(u x)^2+p.avg h*u x))=_
  simp only [mul_add,sum_add_distrib,mul_left_comm _ σ,mul_left_comm _ (p.avg h),←mul_sum]
  change σ*p.avg (fun x ↦ (u x)^2)+p.avg h*p.avg u=_
  rw [un,uc,mul_one,mul_zero,add_zero]

/-- A normalized optimizer with a nonzero doubly centered singular
mode has a positive-gain rectangle whenever σ>(1−α)d. -/
theorem optimized_mode (p : Law X) (q : Law Y) (M : X→Y→ℝ) (α d : ℝ)
    (ha : 0≤α) (h1 : α≤1) (hd : 0≤d) (lo : ∀ x y,0≤M x y) (hi : ∀ x y,M x y≤1)
    (total : mean p q M=d) (opt : Envelope p q M α d)
    (u : X→ℝ) (v : Y→ℝ) (σ b : ℝ) (sp : 0<σ) (bp : 0≤b) (gain : b<σ-(1-α)*d)
    (uc : p.avg u=0) (vc : q.avg v=0)
    (un : p.avg (fun x ↦ (u x)^2)=1) (vn : q.avg (fun y ↦ (v y)^2)=1)
    (rows : Response p q M u v σ) (cols : Response q p (fun y x ↦ M x y) v u σ) :
    ∃ A : Finset X,∃ C : Finset Y,let mass := p.prob A*q.prob C
      σ^2*(σ-(1-α)*d-b)/4 ≤ mass ∧
      b*mass<rect (fun x y ↦ p.weight x*q.weight y*(M x y-d)) A C :=
  optimizer_gain p q M α d ha h1 hd hi total opt u v σ b sp bp gain
    (response_envelope p q M u v σ sp lo hi vc vn rows)
    (response_envelope q p _ v u σ sp (fun y x ↦ lo x y) (fun y x ↦ hi x y) uc un cols)
    uc vc un vn (response_dot p q M u v σ d uc vc un rows)

/-- The maximizing objective limits every doubly centered singular
mode of the physical table. This bound accounts for the mass paid to
obtain the density gain. -/
theorem mode_ceiling (p : Law X) (q : Law Y) (M : X→Y→ℝ) (α d : ℝ)
    (ha : 0≤α) (h1 : α≤1) (hd : 0≤d) (lo : ∀ x y,0≤M x y) (hi : ∀ x y,M x y≤1)
    (total : mean p q M=d) (opt : Envelope p q M α d)
    (u : X→ℝ) (v : Y→ℝ) (σ b : ℝ) (sp : 0<σ) (bp : 0≤b) (gain : b<σ-(1-α)*d)
    (uc : p.avg u=0) (vc : q.avg v=0)
    (un : p.avg (fun x ↦ (u x)^2)=1) (vn : q.avg (fun y ↦ (v y)^2)=1)
    (rows : Response p q M u v σ) (cols : Response q p (fun y x ↦ M x y) v u σ) :
    (d+b)*(σ^2*(σ-(1-α)*d-b)/4)^(1-α)<d := by
  obtain ⟨A,C,thick,dense⟩ := optimized_mode p q M α d ha h1 hd lo hi total opt u v σ b sp bp gain
    uc vc un vn rows cols
  let m := p.prob A*q.prob C
  let δ := σ^2*(σ-(1-α)*d-b)/4
  have dp : 0<δ := div_pos (mul_pos (sq_pos_of_pos sp) (sub_pos.mpr gain)) (by norm_num)
  have mp : 0<m := dp.trans_le thick
  have identity : rect (fun x y ↦ p.weight x*q.weight y*(M x y-d)) A C=edgeMass p q M A C-d*m := by
    simp only [rect,edgeMass,m,Law.prob,mul_sub,sum_sub_distrib,sum_mul_sum,mul_sum]
    congr 1
    rw [sum_comm]
    simp_rw [sum_mul,mul_sum]
    exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))
  rw [identity] at dense
  change b*m<edgeMass p q M A C-d*m at dense
  have cap : edgeMass p q M A C≤d*m^α := opt A C
  have upper : (d+b)*m<d*m^α := by linarith
  have product : m^(1-α)*m^α=m := by rw [←Real.rpow_add mp]; simp
  have exactCap : (d+b)*m^(1-α)<d := by
    have cmp : (d+b)*m^(1-α)*m^α<d*m^α := by rwa [mul_assoc,product]
    exact lt_of_mul_lt_mul_right cmp (Real.rpow_nonneg mp.le _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dp.le thick (sub_nonneg.mpr h1))
    (add_nonneg hd bp)) exactCap

end
end LogRank.SpectralThresholdGain
