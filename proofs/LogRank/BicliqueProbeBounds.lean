import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-! Physical row and column probes in arbitrary finite Boolean tables.
Let t be the probability that k independent row labels and k independent
column labels form an all-positive grid, and suppose t = u^(k*k) > 0.
For every 0 < ε ≤ 1, some k−1 probes on each side define a simultaneously
dense and large rectangle: its mass is at least ε u^(2k−1) and its
conditional positive density is at least (1−ε)u. The rectangle uses
all-positive neighborhoods on both sides. Without a mass threshold,
the best positive-mass probe rectangle has conditional density ≥ u.

For any benchmark rectangle of mass δ and density a, double Jensen
gives t ≥ δ^k a^(k*k). All averages use arbitrary product probabilities.
The formal estimates also apply to [0,1]-valued kernels by multiplying
their weights along the sampled edges. -/

namespace LogRank.BicliqueProbeBounds
open Finset

noncomputable section
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

structure Law (X : Type*) [Fintype X] where
  weight : X→ℝ
  nonneg : ∀ x,0≤weight x
  total : ∑ x,weight x=1

def Law.avg (p : Law X) (f : X→ℝ) := ∑ x,p.weight x*f x

theorem Law.mono (p : Law X) {f g : X→ℝ} (h : ∀ x,f x≤g x) : p.avg f≤p.avg g :=
  sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.nonneg x))

theorem Law.pos (p : Law X) {f : X→ℝ} (h : ∀ x,0≤f x) : 0≤p.avg f :=
  sum_nonneg (fun x _ ↦ mul_nonneg (p.nonneg x) (h x))

theorem Law.const (p : Law X) (c : ℝ) : p.avg (fun _ ↦ c)=c := by
  simp only [Law.avg,←sum_mul,p.total,one_mul]

theorem Law.swap (p : Law X) (q : Law Y) (f : X→Y→ℝ) :
    p.avg (fun x ↦ q.avg (f x))=q.avg (fun y ↦ p.avg (fun x ↦ f x y)) := by
  unfold Law.avg
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by ring))

def Law.iid (p : Law X) (k : ℕ) : Law (Fin k→X) where
  weight x := ∏ i,p.weight (x i)
  nonneg _ := prod_nonneg (fun _ _ ↦ p.nonneg _)
  total := by
    rw [←Fintype.prod_sum (fun (_ : Fin k) x ↦ p.weight x)]
    simp [p.total]

theorem Law.independent (p : Law X) {k : ℕ} (f : Fin k→X→ℝ) :
    (p.iid k).avg (fun x ↦ ∏ i,f i (x i))=∏ i,p.avg (f i) := by
  unfold Law.avg
  change (∑ x : Fin k→X,(∏ i,p.weight (x i))*∏ i,f i (x i))=_
  simp_rw [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x ↦ p.weight x*f i x)).symm

private theorem normalized_Holder (p : Law X) {k : ℕ} (pos : 0<k)
    (f : Fin k→X→ℝ) (nonneg : ∀ i x,0≤f i x)
    (unit : ∀ i,p.avg (fun x ↦ (f i x)^k)≤1) : p.avg (fun x ↦ ∏ i,f i x)≤1 := by
  have kp : 0<(k:ℝ) := by exact_mod_cast pos
  have normW : ∑ _i : Fin k,(k:ℝ)⁻¹=1 := by simp [ne_of_gt kp]
  have amgm (x : X) : ∏ i,f i x ≤ ∑ i,(k:ℝ)⁻¹*(f i x)^k := by
    have base := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin k ↦ (k:ℝ)⁻¹)
      (fun i ↦ (f i x)^k) (fun _ _ ↦ (inv_nonneg.mpr kp.le)) normW (fun i _ ↦ pow_nonneg (nonneg i x) _)
    have elem (i) : ((f i x)^k)^((k:ℝ)⁻¹)=f i x := by
      rw [←Real.rpow_natCast,(Real.rpow_mul (nonneg i x) _ _).symm,mul_inv_cancel₀ kp.ne',Real.rpow_one]
    simpa only [elem] using base
  apply (p.mono amgm).trans
  unfold Law.avg
  simp_rw [mul_sum]
  rw [sum_comm,←normW]
  apply sum_le_sum
  intro i _
  have h : (∑ x,p.weight x*((k:ℝ)⁻¹*(f i x)^k))=(k:ℝ)⁻¹*p.avg (fun x ↦ (f i x)^k) := by
    rw [Law.avg,mul_sum]
    exact sum_congr rfl (fun _ _ ↦ by ring)
  rw [h]
  exact (mul_le_mul_of_nonneg_left (unit i) (inv_nonneg.mpr kp.le)).trans_eq (mul_one _)

/-- Edge-decorated K_{k,k} homomorphism density, integrating column
labels first. All vertex labels are sampled independently. -/
def grid (p : Law X) (q : Law Y) (k : ℕ) (F : Fin k→Fin k→X→Y→ℝ) :=
  (p.iid k).avg (fun x ↦ ∏ j,q.avg (fun y ↦ ∏ i,F i j (x i) y))

def density (p : Law X) (q : Law Y) (k : ℕ) (W : X→Y→ℝ) :=
  grid p q k (fun _ _ ↦ W)

theorem grid_swap (p : Law X) (q : Law Y) (k : ℕ) (F : Fin k→Fin k→X→Y→ℝ) :
    grid p q k F=grid q p k (fun j i y x ↦ F i j x y) := by
  unfold grid
  have expr (x : Fin k→X) :
      (∏ j,q.avg (fun y ↦ ∏ i,F i j (x i) y)) =
      (q.iid k).avg (fun y ↦ ∏ j,∏ i,F i j (x i) (y j)) := (q.independent _).symm
  simp_rw [expr]
  rw [Law.swap]
  apply congrArg (q.iid k).avg
  funext y
  change (p.iid k).avg (fun x ↦ ∏ j,∏ i,F i j (x i) (y j))=_
  simp_rw [Finset.prod_comm (f:=fun j i ↦ F i j _ (y j))]
  exact p.independent (fun i z ↦ ∏ j,F i j z (y j))

/-- Normalized graph Hölder for complete bipartite graphs. If the grid
of each single edge-function repeated throughout has density at most
one, their joint decorated grid also has density at most one. -/
theorem grid_le_one (p : Law X) (q : Law Y) (k : ℕ) (pos : 0<k)
    (F : Fin k→Fin k→X→Y→ℝ) (nonneg : ∀ i j x y,0≤F i j x y)
    (unit : ∀ i j,density p q k (F i j)≤1) : grid p q k F≤1 := by
  apply normalized_Holder (p.iid k) pos (fun j x ↦ q.avg (fun y ↦ ∏ i,F i j (x i) y))
    (fun _ _ ↦ q.pos (fun _ ↦ prod_nonneg (fun _ _ ↦ nonneg ..)))
  intro j
  have clone : (p.iid k).avg (fun x ↦ (q.avg (fun y ↦ ∏ i,F i j (x i) y))^k) =
      grid p q k (fun i _ ↦ F i j) := by simp [grid]
  rw [clone,grid_swap]
  apply normalized_Holder (q.iid k) pos (fun i y ↦ p.avg (fun x ↦ ∏ l,F i j x (y l)))
    (fun _ _ ↦ p.pos (fun _ ↦ prod_nonneg (fun _ _ ↦ nonneg ..)))
  intro i
  have mirror := grid_swap p q k (fun _ _ ↦ F i j)
  exact (show (q.iid k).avg (fun y ↦ (p.avg (fun x ↦ ∏ l,F i j x (y l)))^k)=density p q k (F i j) by
    rw [density,mirror]; simp [grid]).le.trans (unit i j)

theorem Law.scale (p : Law X) (c : ℝ) (f : X→ℝ) :
    p.avg (fun x ↦ c*f x)=c*p.avg f := by
  simp only [Law.avg,mul_sum]
  exact sum_congr rfl (fun _ _ ↦ by ring)

theorem grid_scale (p : Law X) (q : Law Y) (k : ℕ) (c : Fin k→Fin k→ℝ)
    (F : Fin k→Fin k→X→Y→ℝ) :
    grid p q k (fun i j x y ↦ c i j*F i j x y)=(∏ j,∏ i,c i j)*grid p q k F := by
  simp only [grid,prod_mul_distrib,Law.scale]

/-- A missing edge has constant kernel one. The edge mask is arbitrary. -/
def masked {k : ℕ} (E : Finset (Fin k×Fin k)) (W : X→Y→ℝ) (i j : Fin k) (x : X) (y : Y) :=
  if (i,j)∈E then W x y else 1

/-- Every subgraph of K_{k,k} has homomorphism density at most u raised
to its number of edges, whenever its full-grid density is at most u^(k²).
This works for arbitrary nonnegative real kernels. -/
theorem subgraph (p : Law X) (q : Law Y) (k : ℕ) (pos : 0<k) (E : Finset (Fin k×Fin k))
    (W : X→Y→ℝ) (nonneg : ∀ x y,0≤W x y) (u : ℝ) (hu : 0<u)
    (full : density p q k W≤u^(k*k)) : grid p q k (masked E W)≤u^E.card := by
  classical
  let V := fun x y ↦ u⁻¹*W x y
  have scaled : density p q k V = (u^(k*k))⁻¹*density p q k W := by
    change grid p q k (fun _ _ x y ↦ u⁻¹*W x y)=_
    rw [grid_scale p q k (fun _ _ ↦ u⁻¹) (fun _ _ ↦ W)]
    simp [density,pow_mul]
  have one : density p q k V ≤ 1 := by
    rw [scaled]
    exact (mul_le_mul_of_nonneg_left full (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  have bounded := grid_le_one p q k pos (masked E V) (fun i j x y ↦ by
    by_cases h:(i,j)∈E <;> simp [masked,h,V,mul_nonneg hu.le (nonneg x y), mul_nonneg (inv_nonneg.mpr hu.le) (nonneg x y)])
    (fun i j ↦ by
      by_cases h:(i,j)∈E
      · rw [show masked E V i j=V from funext (fun x ↦ funext (fun y ↦ if_pos h))]
        exact one
      · simp [masked,h,density,grid,Law.const])
  let c (i j : Fin k) := if (i,j)∈E then u else 1
  have recovers : masked E W=fun i j x y ↦ c i j*masked E V i j x y := by
    funext i j x y
    by_cases e:(i,j)∈E <;> simp [c,masked,e,V,←mul_assoc,hu.ne']
  have factor : (∏ j,∏ i,c i j)=u^E.card := by
    rw [Finset.prod_comm]
    change (∏ i,∏ j,if (i,j)∈E then u else 1)=_
    rw [←Fintype.prod_prod_type (fun z : Fin k × Fin k ↦ if z∈E then u else 1),←prod_filter]
    simp
  rw [recovers,grid_scale,factor]
  exact (mul_le_mul_of_nonneg_left bounded (pow_nonneg hu.le _)).trans_eq (mul_one _)

theorem Law.iid_succ (p : Law X) (m : ℕ) (f : (Fin (m+1)→X)→ℝ) :
    (p.iid (m+1)).avg f=(p.iid m).avg (fun x ↦ p.avg (fun a ↦ f (Fin.cons a x))) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (m+1) ↦ X)
  unfold Law.avg
  rw [←e.sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  change (∏ i,p.weight ((Fin.cons a x : Fin (m+1)→X) i))*f (Fin.cons a x) = (∏ i,p.weight (x i))*(p.weight a*f (Fin.cons a x))
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

def sample (p : Law X) (q : Law Y) (m : ℕ) (f : (Fin m→X)→(Fin m→Y)→ℝ) :=
  (p.iid m).avg (fun x ↦ (q.iid m).avg (f x))

theorem grid_full (p : Law X) (q : Law Y) (k : ℕ) (F : Fin k→Fin k→X→Y→ℝ) :
    grid p q k F=sample p q k (fun x y ↦ ∏ j,∏ i,F i j (x i) (y j)) := by
  apply congrArg (p.iid k).avg
  funext x
  exact (q.independent (fun j y ↦ ∏ i,F i j (x i) y)).symm

/-- Freeze the m samples on each side, integrating the two free labels
last. This is pure independence, before testing graph edges. -/
theorem freeze (p : Law X) (q : Law Y) (m : ℕ)
    (f : (Fin (m+1)→X)→(Fin (m+1)→Y)→ℝ) :
    sample p q (m+1) f=sample p q m (fun x y ↦ p.avg (fun a ↦ q.avg (fun b ↦ f (Fin.cons a x) (Fin.cons b y)))) := by
  unfold sample
  rw [Law.iid_succ]
  apply congrArg (p.iid m).avg
  funext x
  change p.avg (fun a ↦ (q.iid (m+1)).avg (f (Fin.cons a x)))=_
  simp_rw [q.iid_succ m]
  exact Law.swap .. 

/-- Weight of the already exposed m-by-m core. -/
def core {m : ℕ} (W : X→Y→ℝ) (x : Fin m→X) (y : Fin m→Y) :=
  ∏ j,∏ i,W (x i) (y j)

/-- Weighted mass of the free endpoint inside the two intersections of
positive neighborhoods, with an additional free-edge kernel V. -/
def fiber {m : ℕ} (p : Law X) (q : Law Y) (W V : X→Y→ℝ) (x : Fin m→X) (y : Fin m→Y) :=
  p.avg (fun a ↦ q.avg (fun b ↦ (∏ j,W a (y j))*(∏ i,W (x i) b)*V a b))

def probeMass {m : ℕ} (p : Law X) (q : Law Y) (W : X→Y→ℝ) :=
  fiber (m:=m) p q W (fun _ _ ↦ 1)

/-- A grid whose free corner uses V, its two free stars use B, and its
already fixed core uses W. -/
def cornerKernel {m : ℕ} (W B V : X→Y→ℝ) (i j : Fin (m+1)) : X→Y→ℝ :=
  if i=0 then (if j=0 then V else B) else (if j=0 then B else W)

theorem conditioned (p : Law X) (q : Law Y) (m : ℕ) (W B V : X→Y→ℝ) :
    grid p q (m+1) (cornerKernel W B V)=
    sample p q m (fun x y ↦ core W x y*fiber p q B V x y) := by
  rw [grid_full,freeze]
  apply congrArg (p.iid m).avg
  funext x
  apply congrArg (q.iid m).avg
  funext y
  change p.avg _=core W x y*p.avg _
  rw [←Law.scale]
  apply congrArg p.avg
  funext a
  change q.avg _=core W x y*q.avg _
  rw [←Law.scale]
  apply congrArg q.avg
  funext b
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,cornerKernel,if_true,
    Fin.succ_ne_zero,if_false,prod_mul_distrib,core]
  ring

private theorem corner_counts (p : Law X) (q : Law Y) (m : ℕ) (W : X→Y→ℝ)
    (nonneg : ∀ x y,0≤W x y) (u : ℝ) (hu : 0<u) (full : density p q (m+1) W=u^((m+1)*(m+1))) :
    sample p q m (fun x y ↦ core W x y*fiber p q W W x y)=u^((m+1)*(m+1)) ∧
    sample p q m (fun x y ↦ core W x y*probeMass p q W x y)≤u^(m*m+2*m) ∧
    sample p q m (core W)≤u^(m*m) := by
  classical
  let E := (univ : Finset (Fin (m+1)×Fin (m+1))).erase (0,0)
  let A := (univ : Finset (Fin (m+1))).erase 0
  have eSize : E.card=m*m+2*m := by simp [E,add_mul,mul_add]; omega
  have aSize : (A×ˢA).card=m*m := by simp [A]
  have fullK : cornerKernel (m:=m) W W W=(fun _ _ ↦ W) := by
    funext i j x y
    simp [cornerKernel]
  have missK : masked E W=cornerKernel W W (fun _ _ ↦ 1) := by
    funext i j x y
    by_cases hi:i=0 <;> by_cases hj:j=0 <;> simp [E,masked,cornerKernel,hi,hj,Prod.ext_iff]
  have coreK : masked (A×ˢA) W=cornerKernel W (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    funext i j x y
    by_cases hi:i=0 <;> by_cases hj:j=0 <;> simp [A,masked,cornerKernel,hi,hj]
  have missing := subgraph p q (m+1) (Nat.succ_pos m) E W nonneg u hu full.le
  have small := subgraph p q (m+1) (Nat.succ_pos m) (A×ˢA) W nonneg u hu full.le
  rw [missK,conditioned,eSize] at missing
  rw [coreK,conditioned,aSize] at small
  refine ⟨?_,missing,?_⟩
  · rw [←conditioned,fullK]; exact full
  · simpa [fiber,Law.const] using small

private theorem Law.sub_scale (p : Law X) (f g : X→ℝ) (c : ℝ) :
    p.avg (fun x ↦ f x-c*g x)=p.avg f-c*p.avg g := by
  rw [←p.scale c g]
  simp only [Law.avg,mul_sub,sum_sub_distrib]

private theorem sample_mono (p : Law X) (q : Law Y) (m : ℕ) {f g : (Fin m→X)→(Fin m→Y)→ℝ}
    (le : ∀ x y,f x y≤g x y) : sample p q m f≤sample p q m g :=
  (p.iid m).mono (fun x ↦ (q.iid m).mono (le x))

private theorem nonempty_law (p : Law X) : Nonempty X := by
  by_contra e
  letI : IsEmpty X := ⟨fun x ↦ e ⟨x⟩⟩
  have h := p.total
  simp at h

/-- Let the full K_{m+1,m+1} density be u^((m+1)^2). Some pattern of m
positive physical probes per side has mass at least ε u^(2m+1) and
conditional density at least (1−ε)u. For kernels in [0,1] the same
statement uses the corresponding products of kernel weights. -/
theorem witness (p : Law X) (q : Law Y) (m : ℕ) (W : X→Y→ℝ)
    (nonneg : ∀ x y,0≤W x y) (bounded : ∀ x y,W x y≤1) (u ε : ℝ)
    (hu : 0<u) (he : 0<ε) (he1 : ε≤1) (full : density p q (m+1) W=u^((m+1)*(m+1))) :
    ∃ x : Fin m→X,∃ y : Fin m→Y,
      ε*u^(2*m+1)≤probeMass p q W x y ∧ (1-ε)*u*probeMass p q W x y≤fiber p q W W x y := by
  classical
  letI := nonempty_law p
  letI := nonempty_law q
  let target := (1-ε)*u
  let gap (x : Fin m→X) (y : Fin m→Y) := fiber p q W W x y-target*probeMass p q W x y
  obtain ⟨⟨a,b⟩,_,maxi⟩ := exists_max_image (univ : Finset ((Fin m→X)×(Fin m→Y))) (fun z ↦ gap z.1 z.2) univ_nonempty
  let d := gap a b
  have corePos (x : Fin m→X) (y : Fin m→Y) : 0≤core W x y :=
    prod_nonneg (fun _ _ ↦ prod_nonneg (fun _ _ ↦ nonneg ..))
  have targetPos : 0≤target := mul_nonneg (sub_nonneg.mpr he1) hu.le
  obtain ⟨count,missing,small⟩ := corner_counts p q m W nonneg u hu full
  have identity : sample p q m (fun x y ↦ core W x y*gap x y) =
      sample p q m (fun x y ↦ core W x y*fiber p q W W x y)-
      target*sample p q m (fun x y ↦ core W x y*probeMass p q W x y) := by
    unfold sample gap
    simp only [mul_sub, mul_left_comm _ target,Law.sub_scale]
  have lim : sample p q m (fun x y ↦ core W x y*gap x y)≤ d*sample p q m (core W) := by
    calc _ ≤ sample p q m (fun x y ↦ d*core W x y) := by
           apply sample_mono
           intro x y
           exact (mul_le_mul_of_nonneg_left (maxi (x,y) (mem_univ _)) (corePos x y)).trans_eq (mul_comm _ _)
         _ = _ := by simp only [sample,Law.scale]
  rw [identity,count] at lim
  have diff : u^((m+1)*(m+1))-target*u^(m*m+2*m) = ε*u^(2*m+1)*u^(m*m) := by
    rw [show (m+1)*(m+1)=m*m+2*m+1 by ring,pow_succ,pow_add,pow_succ]
    dsimp [target]
    ring
  have low := (sub_le_sub_left (mul_le_mul_of_nonneg_left missing targetPos) _).trans lim
  rw [diff] at low
  have ct : 0≤sample p q m (core W) := (p.iid m).pos (fun x ↦ (q.iid m).pos (corePos x))
  have dp : 0<d := by
    by_contra! h
    have z := mul_nonpos_of_nonpos_of_nonneg h ct
    exact (not_le_of_gt (by positivity : 0<ε*u^(2*m+1)*u^(m*m))) (low.trans z)
  have bound : ε*u^(2*m+1)≤d := le_of_mul_le_mul_right
    (low.trans (mul_le_mul_of_nonneg_left small dp.le)) (pow_pos hu _)
  refine ⟨a,b,bound.trans ?_,?_⟩
  · have head : fiber p q W W a b≤probeMass p q W a b := by
      apply p.mono
      intro x
      apply q.mono
      intro y
      exact mul_le_mul_of_nonneg_left (bounded x y)
        (mul_nonneg (prod_nonneg (fun _ _ ↦ nonneg ..)) (prod_nonneg (fun _ _ ↦ nonneg ..)))
    have massPos : 0≤probeMass p q W a b := p.pos (fun _ ↦ q.pos (fun _ ↦ mul_nonneg
      (mul_nonneg (prod_nonneg (fun _ _ ↦ nonneg ..)) (prod_nonneg (fun _ _ ↦ nonneg ..))) zero_le_one))
    exact (sub_le_self _ (mul_nonneg targetPos massPos)).trans head
  · exact sub_nonneg.mp dp.le


private theorem Law.jensen_power (p : Law X) (f : X→ℝ) (nonneg : ∀ x,0≤f x) (k : ℕ) :
    (p.avg f)^k≤p.avg (fun x ↦ (f x)^k) :=
  (convexOn_pow (𝕜:=ℝ) k).map_sum_le (fun x _ ↦ p.nonneg x) p.total (fun x _ ↦ nonneg x)

/-- The complete bipartite graph satisfies the Sidorenko inequality
under every product probability law. -/
theorem sidorenko (p : Law X) (q : Law Y) (k : ℕ) (W : X→Y→ℝ) (nonneg : ∀ x y,0≤W x y) :
    (p.avg (fun x ↦ q.avg (W x)))^(k*k) ≤ density p q k W := by
  let G (x : Fin k→X) := q.avg (fun y ↦ ∏ i,W (x i) y)
  have base : (p.avg (fun x ↦ q.avg (W x)))^k≤(p.iid k).avg G := by
    rw [p.swap q W]
    apply (q.jensen_power (fun y ↦ p.avg (fun x ↦ W x y)) (fun y ↦ p.pos (fun x ↦ nonneg x y)) k).trans_eq
    unfold G
    rw [Law.swap]
    apply congrArg q.avg
    funext y
    simpa using (p.independent (fun (_:Fin k) x ↦ W x y)).symm
  have lo := pow_le_pow_left₀ (pow_nonneg (p.pos (fun x ↦ q.pos (nonneg x))) k) base k
  rw [pow_mul]
  apply lo.trans
  simpa [density,grid,G] using (p.iid k).jensen_power G (fun x ↦ q.pos (fun _ ↦ prod_nonneg (fun _ _ ↦ nonneg ..))) k

def Law.prob (p : Law X) (A : Finset X) := ∑ x∈A,p.weight x

open scoped Classical in
def Law.condition (p : Law X) (A : Finset X) (ha : 0<p.prob A) : Law X where
  weight x := (if x∈A then p.weight x else 0)/p.prob A
  nonneg x := div_nonneg (by split <;> first | exact p.nonneg _ | exact le_rfl) ha.le
  total := by rw [←sum_div,←sum_filter]; simpa [Law.prob,ha.ne'] using div_self ha.ne'

private theorem Law.condition_iid (p : Law X) (A : Finset X) (ha : 0<p.prob A) (k : ℕ) (x : Fin k→X) :
    (p.prob A)^k*((p.condition A ha).iid k).weight x≤(p.iid k).weight x := by
  classical
  calc _ = ∏ i,(p.prob A)*(p.condition A ha).weight (x i) := by simp [iid,prod_mul_distrib]
       _ ≤ _ := by
          apply prod_le_prod (fun _ _ ↦ mul_nonneg ha.le ((p.condition A ha).nonneg _))
          intro i _
          by_cases h:x i∈A <;> simp [Law.condition,h,ha.ne',p.nonneg,mul_div_cancel₀]

/-- A benchmark rectangle of mass δ and relative positive density a
contributes at least δ^k a^(k²) to the whole table's biclique density. -/
theorem rectangle_bound (p : Law X) (q : Law Y) (k : ℕ) (W : X→Y→ℝ)
    (nonneg : ∀ x y,0≤W x y) (A : Finset X) (B : Finset Y) (ha : 0<p.prob A) (hb : 0<q.prob B) :
    (p.prob A*q.prob B)^k*((p.condition A ha).avg (fun x ↦ (q.condition B hb).avg (W x)))^(k*k)
      ≤density p q k W := by
  let c := p.condition A ha
  let d := q.condition B hb
  apply (mul_le_mul_of_nonneg_left (sidorenko c d k W nonneg) (pow_nonneg (mul_nonneg ha.le hb.le) k)).trans
  simp only [density,grid_full,sample,Law.avg,mul_sum,mul_pow]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  let T := ∏ j,∏ i,W (x i) (y j)
  have tn : 0≤T := prod_nonneg (fun _ _ ↦ prod_nonneg (fun _ _ ↦ nonneg ..))
  have comparison := mul_le_mul (p.condition_iid A ha k x) (q.condition_iid B hb k y)
    (mul_nonneg (pow_nonneg hb.le k) ((d.iid k).nonneg y)) ((p.iid k).nonneg x)
  calc (p.prob A^k*q.prob B^k)*((c.iid k).weight x*((d.iid k).weight y*T)) =
      ((p.prob A^k*(c.iid k).weight x)*(q.prob B^k*(d.iid k).weight y))*T := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right comparison tn).trans_eq (mul_assoc ..)


/-- A positive-mass cell attains at least the full biclique-density
root, with no multiplicative loss in density. -/
theorem exact_witness (p : Law X) (q : Law Y) (m : ℕ) (W : X→Y→ℝ)
    (nonneg : ∀ x y,0≤W x y) (bounded : ∀ x y,W x y≤1) (u : ℝ)
    (hu : 0<u) (full : density p q (m+1) W=u^((m+1)*(m+1))) :
    ∃ x : Fin m→X,∃ y : Fin m→Y,0<probeMass p q W x y ∧
      u*probeMass p q W x y≤fiber p q W W x y := by
  classical
  letI := nonempty_law p
  letI := nonempty_law q
  let mass := probeMass (m:=m) p q W
  let edge := fiber (m:=m) p q W W
  let rate (x : Fin m→X) (y : Fin m→Y) := edge x y/mass x y
  obtain ⟨⟨a,b⟩,_,maxi⟩ := exists_max_image (univ : Finset ((Fin m→X)×(Fin m→Y))) (fun z ↦ rate z.1 z.2) univ_nonempty
  have almost (ε : ℝ) (he : 0<ε) (h1 : ε≤1) : (1-ε)*u≤rate a b := by
    obtain ⟨x,y,thick,dense⟩ := witness p q m W nonneg bounded u ε hu he h1 full
    have pos : 0<mass x y := lt_of_lt_of_le (by positivity : 0<ε*u^(2*m+1)) thick
    exact ((le_div_iff₀ pos).mpr dense).trans (maxi (x,y) (mem_univ _))
  have pos : 0<rate a b := lt_of_lt_of_le (by linarith : 0<(1-(1:ℝ)/2)*u) (almost (1/2) (by norm_num) (by norm_num))
  have exactRate : u≤rate a b := by
    by_contra! small
    let ε := (u-rate a b)/(2*u)
    have he : 0<ε := div_pos (sub_pos.mpr small) (by positivity)
    have h1 : ε≤1 := (div_le_one (by positivity)).mpr (by linarith)
    have eqn : ε*(2*u)=u-rate a b := div_mul_cancel₀ _ (by positivity)
    have low := almost ε he h1
    nlinarith
  have massNonneg : 0≤mass a b := p.pos (fun _ ↦ q.pos (fun _ ↦ mul_nonneg
      (mul_nonneg (prod_nonneg (fun _ _ ↦ nonneg ..)) (prod_nonneg (fun _ _ ↦ nonneg ..))) zero_le_one))
  have massPos : 0<mass a b := lt_of_le_of_ne massNonneg (fun eqn ↦ by
    change 0<edge a b/mass a b at pos
    rw [←eqn,div_zero] at pos
    exact (lt_irrefl _ pos))
  exact ⟨a,b,massPos,(le_div_iff₀ massPos).mp exactRate⟩

end
end LogRank.BicliqueProbeBounds
