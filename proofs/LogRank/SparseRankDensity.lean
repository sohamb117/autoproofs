import proofs.LogRank.FourCycleSampling
import proofs.LogRank.IntegerRankReduction
import proofs.LogRank.BicliqueProbeBounds

/-! Every positive-density Boolean matrix of real rank R admits a rectangle
of density at least 1/(6√R) and mass at least d²/√R under any finite product
law of global density d. The proof uses physical row and column neighborhoods
after discarding high-degree labels from a maximizing rectangle. -/

namespace LogRank.SparseRankDensity

open Matrix Finset FourCycleSampling BicliqueProbeBounds
open scoped Classical

noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def area (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y) := p.prob A * q.prob B

def edges (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y) :=
  ∑ x ∈ A, p.weight x * ∑ y ∈ B, q.weight y * M x y

private theorem edges_swap (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y) :
    edges M p q A B = edges M.transpose q p B A := by
  unfold edges
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ ↦ sum_congr rfl (fun x _ ↦ by simp [mul_left_comm]))

private theorem nonneg_edges (M : Matrix X Y ℝ) (pos : ∀ x y, 0 ≤ M x y)
    (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y) : 0 ≤ edges M p q A B :=
  sum_nonneg fun x _ ↦ mul_nonneg (p.nonneg _) (sum_nonneg fun y _ ↦ mul_nonneg (q.nonneg _) (pos x y))

private theorem prob_nn (p : Law X) (A : Finset X) : 0 ≤ p.prob A := sum_nonneg (fun x _ ↦ p.nonneg x)

private theorem edge_le_area (M : Matrix X Y ℝ) (bd : ∀ x y, M x y ≤ 1)
    (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y) : edges M p q A B ≤ area p q A B := by
  unfold area edges Law.prob
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (p.nonneg _)
  exact sum_le_sum fun y _ ↦ (mul_le_mul_of_nonneg_left (bd x y) (q.nonneg _)).trans_eq (mul_one _)

private theorem weighted (M : Matrix X Y ℝ) (bin : ∀ x y, M x y=0 ∨ M x y=1)
    (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x,0≤p x) (hq : ∀ y,0≤q y) :
    (∑ x,p x*∑ y,q y*M x y)^2 ≤ (M.rank:ℝ)*energy M p q := by
  classical
  let A := diagonal (fun x ↦ Real.sqrt (p x))*M*diagonal (fun y ↦ Real.sqrt (q y))
  have entry (x : X) (y : Y) : A x y=Real.sqrt (p x)*M x y*Real.sqrt (q y) := by simp [A]
  have normSq (x : X) (y : Y) : (A x y)^2=p x*(q y*M x y) := by
    rw [entry,mul_pow,mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hq _)]
    rcases bin x y with h|h <;> simp [h]
  have corr (x a : X) : (∑ y,A x y*A a y)=Real.sqrt (p x)*Real.sqrt (p a)*(∑ y,q y*M x y*M a y) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [entry,entry,←Real.sq_sqrt (hq y)]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have eqn : (∑ x,∑ a,(∑ y,A x y*A a y)^2)=energy M p q := by
    unfold energy
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    rw [corr,mul_pow,mul_pow,Real.sq_sqrt (hp x),Real.sq_sqrt (hp a),mul_assoc]
  have result := gram_energy A
  simp only [normSq,←mul_sum,eqn] at result
  have rank_le : A.rank ≤ M.rank := (Matrix.rank_mul_le_left (diagonal (fun x ↦ Real.sqrt (p x))*M) _).trans
    (Matrix.rank_mul_le_right _ M)
  exact result.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast rank_le)
    (sum_nonneg fun x _ ↦ mul_nonneg (hp _) (sum_nonneg fun a _ ↦ mul_nonneg (hp _) (sq_nonneg _))))

private def neighborhood (S : Finset X) (f : X → ℝ) := S.filter (fun x ↦ f x = 1)

omit [Fintype X] [Fintype Y] in
private theorem pair_sum (A : Finset X) (B : Finset Y) (f : X → Y → ℝ) :
    (∑ x : A, ∑ y : B, f x.val y.val) = ∑ x ∈ A, ∑ y ∈ B, f x y := by
  simp_rw [Finset.sum_coe_sort B (f _)]
  exact Finset.sum_coe_sort A (fun x ↦ ∑ y ∈ B,f x y)

private theorem anchor (M : Matrix X Y ℝ) (bin : ∀ x y, M x y=0 ∨ M x y=1)
    (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y) (pos : 0 < edges M p q A B) :
    ∃ a ∈ A, ∃ b ∈ B, edges M p q A B ≤ (M.rank:ℝ) *
      edges M p q (neighborhood A (fun x ↦ M x b)) (neighborhood B (M a)) := by
  classical
  have An : A.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro emp
    simp [emp,edges] at pos
  have Bn : B.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro emp
    simp [emp,edges] at pos
  let F := A ×ˢ B
  let wt (s : X × Y) := edges M p q (neighborhood A (fun x ↦ M x s.2)) (neighborhood B (M s.1))
  obtain ⟨⟨a,b⟩,hab,maximal⟩ := exists_max_image F wt (An.product Bn)
  refine ⟨a,(mem_product.mp hab).1,b,(mem_product.mp hab).2,?_⟩
  let N : Matrix A B ℝ := M.submatrix Subtype.val Subtype.val
  let pp (x : A) := p.weight x.val
  let qq (y : B) := q.weight y.val
  have total : (∑ x : A,pp x*∑ y : B,qq y*N x y) = edges M p q A B := by
    simp only [pp,qq,N,submatrix_apply,edges,mul_sum]
    exact pair_sum A B (fun x y ↦ p.weight x*(q.weight y*M x y))
  have cell (u : A) (v : B) : score N pp qq u v = N u v * wt (u.val,v.val) := by
    unfold score wt edges neighborhood
    simp only [sum_filter, mul_sum, pp, qq, N, Matrix.submatrix_apply]
    rw [pair_sum A B (fun x y ↦ p.weight x * (M x v.val * M u.val v.val * (q.weight y * M x y * M u.val y)))]
    apply sum_congr rfl
    intro x _
    rcases bin x v.val with h|h
    · simp [h]
    · simp only [h,if_true,one_mul,mul_sum]
      apply sum_congr rfl
      intro y _
      rcases bin u.val y with e|e
      · simp [e]
      · simp [e]; ring
  have bd := weighted N (fun x y ↦ bin x.val y.val) pp qq (fun x ↦ p.nonneg x.val) (fun y ↦ q.nonneg y.val)
  rw [total,←average_score] at bd
  have est : (∑ u, pp u * ∑ v, qq v * score N pp qq u v) ≤ edges M p q A B * wt (a,b) := by
    rw [←total,sum_mul]
    apply sum_le_sum
    intro u _
    rw [mul_assoc,sum_mul]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg _)
    apply sum_le_sum
    intro v _
    rw [cell,←mul_assoc]
    apply mul_le_mul_of_nonneg_left (maximal _ (mem_product.mpr ⟨u.property,v.property⟩))
    apply mul_nonneg (q.nonneg _)
    rcases bin u.val v.val with h|h <;> simp [N,h]
  have nr := IntegerRankReduction.submatrix_le M (Subtype.val : A → X) (Subtype.val : B → Y)
  have nonneg : 0 ≤ wt (a,b) := nonneg_edges M (fun x y ↦ (bin x y).elim (fun h ↦ h.ge) (fun h ↦ by rw [h]; norm_num)) ..
  have out := bd.trans ((mul_le_mul_of_nonneg_left est (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast nr : (N.rank:ℝ) ≤ M.rank) (mul_nonneg pos.le nonneg)))
  rw [pow_two,←mul_assoc,mul_comm (M.rank:ℝ),mul_assoc] at out
  exact le_of_mul_le_mul_left out pos

private def trim (M : Matrix X Y ℝ) (q : Law Y) (A : Finset X) (B : Finset Y) (s : ℝ) :=
  A.filter (fun x ↦ (∑ y ∈ B, q.weight y*M x y) ≤ 4*s*q.prob B)

private theorem heavy (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y)
    (s : ℝ) (sp : 0 < s)
    (cap : ∀ H, (edges M p q H B)^2 ≤ s^2*area p q A B*area p q H B) :
    4*edges M p q (A \ trim M q A B s) B ≤ s*area p q A B := by
  classical
  let H := A \ trim M q A B s
  let e := edges M p q H B
  have degrees : 4*s*q.prob B*p.prob H ≤ e := by
    unfold e edges Law.prob
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have bad := mem_sdiff.mp hx
    have gt : 4*s*q.prob B < ∑ y ∈ B,q.weight y*M x y :=
      lt_of_not_ge (fun le ↦ bad.2 (mem_filter.mpr ⟨bad.1,le⟩))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left gt.le (p.nonneg _)
  have nonn : 0 ≤ s*area p q A B := mul_nonneg sp.le (mul_nonneg (prob_nn ..) (prob_nn ..))
  by_cases pos : 0 < e
  · apply le_of_mul_le_mul_right (a := e)
    · change 4*e*e ≤ s*area p q A B*e
      calc
        _ ≤ 4*(s^2*area p q A B*area p q H B) := by nlinarith only [cap H,show edges M p q H B=e from rfl]
        _ = s*area p q A B*(4*s*q.prob B*p.prob H) := by unfold area; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left degrees nonn
    · exact pos
  · change 4*e ≤ _
    linarith

private theorem split_edge (M : Matrix X Y ℝ) (p : Law X) (q : Law Y)
    (A H : Finset X) (B : Finset Y) (sub : H ⊆ A) :
    edges M p q (A \ H) B + edges M p q H B = edges M p q A B := by
  classical
  exact Finset.sum_sdiff sub

private theorem left_mono (M : Matrix X Y ℝ) (nonneg : ∀ x y, 0 ≤ M x y)
    (p : Law X) (q : Law Y) {A H : Finset X} (sub : H ⊆ A) (B : Finset Y) :
    edges M p q H B ≤ edges M p q A B := by
  classical
  have e := split_edge M p q A H B sub
  linarith [nonneg_edges M nonneg p q (A \ H) B]

private theorem small_side (S : Finset X) (p : Law X) (A : Finset X) (sub : S ⊆ A)
    (f : X → ℝ) (binary : ∀ x, f x=0 ∨ f x=1) :
    p.prob (neighborhood S f) ≤ ∑ x ∈ A,p.weight x*f x := by
  classical
  have eqn : p.prob (neighborhood S f) = ∑ x ∈ S,p.weight x*f x := by
    unfold Law.prob neighborhood
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    rcases binary x with h|h <;> simp [h]
  rw [eqn]
  apply sum_le_sum_of_subset_of_nonneg sub
  intro x _ _
  rcases binary x with h|h <;> simp [h,p.nonneg]

/-- The maximum of edge mass squared divided by area controls both
marginal tails. A four-cycle then provides a dense neighborhood rectangle. -/
private theorem extract (M : Matrix X Y ℝ) (bin : ∀ x y, M x y=0 ∨ M x y=1)
    (p : Law X) (q : Law Y) (A : Finset X) (B : Finset Y) (s : ℝ) (sp : 0<s)
    (ap : 0<area p q A B) (edge_eq : edges M p q A B = s*area p q A B)
    (cap : ∀ H T, (edges M p q H T)^2 ≤ s^2*area p q A B*area p q H T) :
    ∃ U : Finset X, ∃ V : Finset Y,
      s*area p q A B ≤ 2*(M.rank:ℝ)*edges M p q U V ∧
      area p q U V ≤ 16*s^2*area p q A B := by
  classical
  let L := trim M q A B s
  let T := trim M.transpose p B A s
  have la : L ⊆ A := filter_subset ..
  have tb : T ⊆ B := filter_subset ..
  have nn (x : X) (y : Y) : 0 ≤ M x y := (bin x y).elim (fun h ↦ h.ge) (fun h ↦ by rw [h]; norm_num)
  have hr := heavy M p q A B s sp (fun H ↦ cap H B)
  have hc := heavy M.transpose q p B A s sp (fun H ↦ by
    rw [←edges_swap M p q A H]
    simpa only [area,mul_comm (q.prob B),mul_comm (q.prob H)] using cap A H)
  change 4*edges M.transpose q p (B \ T) A ≤ _ at hc
  rw [←edges_swap M p q A (B \ T)] at hc
  have sa := split_edge M p q A L B la
  have sb := split_edge M.transpose q p B T L tb
  rw [←edges_swap M p q L (B \ T),←edges_swap M p q L T,←edges_swap M p q L B] at sb
  have sub := left_mono M nn p q la (B \ T)
  have bound : s*area p q A B ≤ 2*edges M p q L T := by
    change 4*edges M p q (A \ L) B ≤ _ at hr
    have swap : area q p B A = area p q A B := mul_comm ..
    rw [swap] at hc
    linarith
  have live : 0 < edges M p q L T := by linarith [mul_pos sp ap]
  obtain ⟨a,ha,b,hb,lower⟩ := anchor M bin p q L T live
  let U := neighborhood L (fun x ↦ M x b)
  let V := neighborhood T (M a)
  refine ⟨U,V,?_,?_⟩
  · rw [mul_assoc]
    exact bound.trans (mul_le_mul_of_nonneg_left lower (by norm_num))
  · have ub := (small_side L p A la (fun x ↦ M x b) (fun x ↦ bin x b)).trans (mem_filter.mp hb).2
    have vb := (small_side T q B tb (M a) (bin a)).trans (mem_filter.mp ha).2
    calc area p q U V ≤ (4*s*p.prob A)*(4*s*q.prob B) := mul_le_mul ub vb (prob_nn ..)
            (mul_nonneg (by positivity) (prob_nn ..))
         _ = _ := by unfold area; ring

/-- Under any finite product distribution, a Boolean matrix of positive
one-density d and positive rank R contains a rectangle of mass at least
d²/√R and conditional one-density at least 1/(6√R). The inequalities are
written without division to allow laws with individual zero weights. -/
theorem rectangle (M : Matrix X Y ℝ) (bin : ∀ x y, M x y=0 ∨ M x y=1)
    (p : Law X) (q : Law Y) (d : ℝ) (density : edges M p q univ univ = d) (dp : 0<d) :
    ∃ U : Finset X, ∃ V : Finset Y,
      d^2 ≤ Real.sqrt M.rank * area p q U V ∧
      area p q U V ≤ 6*Real.sqrt M.rank * edges M p q U V := by
  classical
  have rank_pos : 0<M.rank := by
    apply Nat.pos_of_ne_zero
    intro zero
    have b := weighted M bin p.weight q.weight p.nonneg q.nonneg
    change (edges M p q univ univ)^2 ≤ (M.rank:ℝ)*_ at b
    rw [density,zero,Nat.cast_zero,zero_mul] at b
    exact (not_le_of_gt (sq_pos_of_pos dp)) b
  let E := edges M p q
  let m := area p q
  let obj (z : Finset X × Finset Y) := (E z.1 z.2)^2 / m z.1 z.2
  obtain ⟨⟨A,B⟩,_,best⟩ := exists_max_image univ obj univ_nonempty
  have cap0 (U : Finset X) (V : Finset Y) : obj (U,V) ≤ obj (A,B) := best (U,V) (mem_univ _)
  have whole : m univ univ = 1 := by simp [m,area,Law.prob,p.total,q.total]
  have initial := cap0 univ univ
  change (edges M p q univ univ)^2 / m univ univ ≤ obj (A,B) at initial
  rw [density,whole,div_one] at initial
  have nn (x : X) (y : Y) : 0 ≤ M x y := (bin x y).elim (fun h ↦ h.ge) (fun h ↦ by rw [h]; norm_num)
  have bd (x : X) (y : Y) : M x y ≤ 1 := (bin x y).elim (fun h ↦ by rw [h]; norm_num) (fun h ↦ h.le)
  have mc (U : Finset X) (V : Finset Y) : 0 ≤ m U V := mul_nonneg (prob_nn ..) (prob_nn ..)
  have ap : 0<m A B := by
    by_contra! h
    have z := le_antisymm h (mc A B)
    change d^2 ≤ (E A B)^2 / m A B at initial
    rw [z,div_zero] at initial
    nlinarith [sq_pos_of_pos dp]
  let s := E A B / m A B
  have edge_eq : E A B = s*m A B := (div_mul_cancel₀ _ ap.ne').symm
  have obj_eq : obj (A,B) = s^2*m A B := by
    change (E A B)^2 / m A B = _
    rw [edge_eq]
    field_simp
    ring
  rw [obj_eq] at initial
  have sp : 0<s := by
    have sn := div_nonneg (nonneg_edges M nn p q A B) ap.le
    change 0 ≤ s at sn
    apply lt_of_le_of_ne sn
    intro h
    rw [←h,zero_pow (by decide : 2 ≠ 0), zero_mul] at initial
    exact (not_le_of_gt (sq_pos_of_pos dp)) initial
  have s1 : s ≤ 1 := (div_le_one ap).mpr (edge_le_area M bd p q A B)
  let R := Real.sqrt (M.rank:ℝ)
  have rp : (0:ℝ)<M.rank := by exact_mod_cast rank_pos
  have root_pos : 0 < R := Real.sqrt_pos.mpr rp
  have root_sq : R^2 = M.rank := Real.sq_sqrt rp.le
  have root_one : 1 ≤ R := by
    have r1 : (1:ℝ)≤M.rank := by exact_mod_cast rank_pos
    nlinarith
  by_cases stop : 1 ≤ 6*R*s
  · refine ⟨A,B,?_,?_⟩
    · exact initial.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg sp.le (sub_nonneg.mpr s1)] : s^2≤R) ap.le)
    · change m A B ≤ 6*R*E A B
      rw [edge_eq,←mul_assoc]
      simpa using mul_le_mul_of_nonneg_right stop ap.le
  have cap (H : Finset X) (T : Finset Y) : (E H T)^2 ≤ s^2*m A B*m H T := by
    by_cases pos : 0 < m H T
    · apply (div_le_iff₀ pos).mp
      exact (cap0 H T).trans_eq obj_eq
    · have z := le_antisymm (le_of_not_gt pos) (mc H T)
      have e0 : E H T = 0 := le_antisymm ((edge_le_area M bd p q H T).trans z.le) (nonneg_edges M nn ..)
      simp [e0,z]
  obtain ⟨U,V,edge,small⟩ := extract M bin p q A B s sp ap edge_eq cap
  change s*m A B ≤ 2*(M.rank:ℝ)*E U V at edge
  change m U V ≤ 16*s^2*m A B at small
  have rs : 6*R*s ≤ 1 := le_of_not_ge stop
  have p1 : 2*(M.rank:ℝ)*s ≤ R := by
    rw [←root_sq]
    nlinarith only [mul_le_mul_of_nonneg_left rs root_pos.le, mul_nonneg (sq_nonneg R) sp.le]
  have p2 : 16*s*(2*(M.rank:ℝ)) ≤ 6*R := by
    rw [←root_sq]
    nlinarith only [mul_le_mul_of_nonneg_left rs root_pos.le, root_pos]
  refine ⟨U,V,?_,?_⟩
  · calc d^2 ≤ s*(s*m A B) := initial.trans_eq (by ring)
         _ ≤ s*(2*(M.rank:ℝ)*E U V) := mul_le_mul_of_nonneg_left edge sp.le
         _ = (2*(M.rank:ℝ)*s)*E U V := by ring
         _ ≤ R*E U V := mul_le_mul_of_nonneg_right p1 (nonneg_edges M nn ..)
         _ ≤ _ := mul_le_mul_of_nonneg_left (edge_le_area M bd p q U V) root_pos.le
  · calc m U V ≤ 16*s*(s*m A B) := small.trans_eq (by ring)
         _ ≤ 16*s*(2*(M.rank:ℝ)*E U V) := mul_le_mul_of_nonneg_left edge (by positivity)
         _ = (16*s*(2*(M.rank:ℝ)))*E U V := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right p2 (nonneg_edges M nn ..)


end
end LogRank.SparseRankDensity
