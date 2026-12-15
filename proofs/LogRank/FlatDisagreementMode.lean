import proofs.LogRank.BicliqueProbeBounds
import proofs.LogRank.FourCycleSampling

/-! A physical row-agreement test on a weighted sign table.

The unnormalized response to the anchor sign on a branch is half the sum
or difference of the two original row-correlation profiles. In a flat table
the restricted centered operator therefore has a squared singular value
equal to the parent squared singular value divided by the branch mass.
Both answers of the same physical query attain the column-restriction
ceiling. The anchor remains centered on each branch when all rows are
balanced.

Without flatness, rank_branch gives a branch of mass at least 1/4 with
squared normalized response at least 3/(2(r+1)), for every finite real
rank-r sign table and every product law. This is a one-step estimate. -/

namespace LogRank.FlatDisagreementMode

open Finset BicliqueProbeBounds
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable (p : Law X) (q : Law Y) (S : X → Y → ℝ)

def corr (a x : X) := q.avg (fun y ↦ S x y * S a y)

open scoped Classical in
def fiber (a b : X) (s : ℝ) : Finset Y := univ.filter (fun y ↦ S a y * S b y = s)

def response (a b : X) (s : ℝ) (x : X) :=
  q.avg (fun y ↦ if y ∈ fiber S a b s then S x y * S a y else 0)

private theorem mix (μ : Law X) (f g : X → ℝ) (a b : ℝ) :
    μ.avg (fun x ↦ a*f x+b*g x) = a*μ.avg f+b*μ.avg g := by
  simp only [Law.avg,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl (fun _ _ ↦ by ring)

private theorem maskAvg (μ : Law X) (A : Finset X) (f : X → ℝ) (h : 0<μ.prob A) :
    μ.prob A * (μ.condition A h).avg f = μ.avg (fun x ↦ if x∈A then f x else 0) := by
  classical
  simp only [Law.avg,Law.condition,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx:x∈A <;> simp [hx,←mul_assoc,mul_div_cancel₀, h.ne']

omit [Fintype X] in
theorem mass_eq (signs : ∀ x y,S x y=1 ∨ S x y= -1) (a b : X)
    (s : ℝ) (hs : s=1 ∨ s= -1) :
    q.prob (fiber S a b s) = (1+s*corr q S a b)/2 := by
  classical
  have ind (y : Y) : (if S a y*S b y=s then (1:ℝ) else 0) =
      (1/2:ℝ)*1+(s/2)*(S b y*S a y) := by
    rcases hs with rfl|rfl <;> rcases signs a y with h|h <;>
      rcases signs b y with k|k <;> norm_num [h,k]
  calc _ = q.avg (fun y ↦ if S a y*S b y=s then (1:ℝ) else 0) := by
            simp [Law.prob,Law.avg,fiber,sum_filter,mul_ite]
       _ = q.avg (fun y ↦ (1/2:ℝ)*1+(s/2)*(S b y*S a y)) := congrArg q.avg (funext ind)
       _ = _ := by rw [mix,Law.const]; unfold corr; ring

omit [Fintype X] in
theorem response_eq (signs : ∀ x y,S x y=1 ∨ S x y= -1) (a b : X)
    (s : ℝ) (hs : s=1 ∨ s= -1) (x : X) :
    response q S a b s x = (corr q S a x+s*corr q S b x)/2 := by
  classical
  have ind (y : Y) : (if y∈fiber S a b s then S x y*S a y else 0) =
      (1/2:ℝ)*(S x y*S a y)+(s/2)*(S x y*S b y) := by
    rcases hs with rfl|rfl <;> rcases signs a y with h|h <;>
      rcases signs b y with k|k <;> norm_num [fiber,h,k] <;> ring
  unfold response
  rw [show (fun y ↦ if y∈fiber S a b s then S x y*S a y else 0)=_ from funext ind,mix]
  unfold corr; ring

omit [Fintype X] in
theorem conditioned_response (a b : X) (s : ℝ) (h : 0<q.prob (fiber S a b s)) (x : X) :
    q.prob (fiber S a b s) * (q.condition _ h).avg (fun y ↦ S x y*S a y) =
      response q S a b s x := maskAvg .. 

omit [Fintype X] in
theorem centered_anchor (signs : ∀ x y,S x y=1 ∨ S x y= -1)
    (rows : ∀ x,q.avg (S x)=0) (a b : X) (s : ℝ) (hs:s=1 ∨ s= -1)
    (hm : 0<q.prob (fiber S a b s)) : (q.condition _ hm).avg (S a)=0 := by
  classical
  apply (mul_eq_zero.mp (show q.prob (fiber S a b s)*(q.condition _ hm).avg (S a)=0 from ?_)).resolve_left hm.ne'
  rw [maskAvg]
  have ind (y : Y) : (if y∈fiber S a b s then S a y else 0) =
      (1/2:ℝ)*S a y+(s/2)*S b y := by
    rcases hs with rfl|rfl <;> rcases signs a y with h|h <;>
      rcases signs b y with k|k <;> norm_num [fiber,h,k]
  rw [show (fun x ↦ if x∈fiber S a b s then S a x else 0)=_ from funext ind,mix,rows,rows]
  ring

/-- The weighted singular response equation on each physical row. -/
def Flat (v₀ : ℝ) : Prop := ∀ a y,p.avg (fun x ↦ S x y*corr q S a x)=v₀*S a y

/-- On either positive-mass branch, the normalized conditional operator
A' and its adjoint have A'*(A' h)=(v₀ / mass) h on that branch. -/
theorem branch_mode (signs : ∀ x y,S x y=1 ∨ S x y= -1)
    {v₀ : ℝ} (flat : Flat p q S v₀) (a b : X) (s : ℝ) (hs:s=1 ∨ s= -1)
    (hm : 0<q.prob (fiber S a b s)) (y : Y) (hy : y∈fiber S a b s) :
    p.avg (fun x ↦ S x y*(q.condition _ hm).avg (fun z ↦ S x z*S a z)) =
      (v₀/q.prob (fiber S a b s))*S a y := by
  classical
  let m := q.prob (fiber S a b s)
  have pref (x : X) : S x y*(q.condition _ hm).avg (fun z ↦ S x z*S a z) =
      (1/(2*m))*(S x y*corr q S a x)+(s/(2*m))*(S x y*corr q S b x) := by
    have id := conditioned_response q S a b s hm x
    rw [response_eq q S signs a b s hs] at id
    have nz : m≠0 := hm.ne'
    change m*_= _ at id
    field_simp [nz]
    nlinarith [congrArg (fun v : ℝ ↦ (2*v)*S x y) id]
  rw [show (fun x ↦ S x y*(q.condition _ hm).avg (fun z ↦ S x z*S a z))=_ from funext pref,mix,flat,flat]
  have eqn : S a y*S b y=s := (mem_filter.mp hy).2
  have same : s*S b y=S a y := by
    rw [←eqn]
    rcases signs b y with h|h <;> simp [h]
  change _=v₀/m*S a y
  have nz : m≠0 := hm.ne'
  field_simp [nz]
  nlinarith [congrArg (fun v : ℝ ↦ v * v₀) same]

/-- The mean square of the correlations to every physical anchor is the
flat squared singular value. -/
theorem corr_energy (signs : ∀ x y,S x y=1 ∨ S x y= -1)
    {v₀ : ℝ} (flat : Flat p q S v₀) (a : X) :
    p.avg (fun x ↦ (corr q S a x)^2)=v₀ := by
  calc _ = p.avg (fun x ↦ q.avg (fun y ↦ corr q S a x*(S x y*S a y))) := by
            congr 1
            funext x
            rw [Law.scale,pow_two]; rfl
       _ = q.avg (fun y ↦ p.avg (fun x ↦ S a y*(S x y*corr q S a x))) := by
            rw [Law.swap]; congr 1; funext y; congr 1; funext x; ring
       _ = q.avg (fun _ ↦ v₀) := by
            congr 1; funext y; rw [Law.scale,flat]
            rcases signs a y with h|h <;> simp [h]
       _ = _ := q.const _


/-- A partner with this correlation bound exists for each actual anchor. -/
theorem balanced_partner (signs : ∀ x y,S x y=1 ∨ S x y= -1)
    {v₀ : ℝ} (flat : Flat p q S v₀) (a : X) :
    ∃ b,(corr q S a b)^2 ≤ v₀ := by
  obtain ⟨b,_,best⟩ := exists_min_image univ (fun x ↦ (corr q S a x)^2) ⟨a,mem_univ a⟩
  refine ⟨b,?_⟩
  calc _ = p.avg (fun _ ↦ (corr q S a b)^2) := (p.const _).symm
       _ ≤ p.avg (fun x ↦ (corr q S a x)^2) := p.mono (fun x ↦ best _ (mem_univ x))
       _ = v₀ := corr_energy p q S signs flat a

/-- Mean squared correlation of two independent weighted physical rows. -/
def fourth := p.avg (fun a ↦ p.avg (fun b ↦ (corr q S a b)^2))

def energy (a b : X) (s : ℝ) := p.avg (fun x ↦ (response q S a b s x)^2)

private theorem avg_add (μ : Law X) (f g : X → ℝ) :
    μ.avg (fun x ↦ f x+g x)=μ.avg f+μ.avg g := by
  simpa using mix μ f g 1 1

theorem siblings (signs : ∀ x y,S x y=1 ∨ S x y= -1) (a b : X) :
    energy p q S a b 1 + energy p q S a b (-1) =
    (p.avg (fun x ↦ (corr q S a x)^2)+p.avg (fun x ↦ (corr q S b x)^2))/2 := by
  unfold energy
  rw [←avg_add]
  have elem (x : X) : (response q S a b 1 x)^2+(response q S a b (-1) x)^2 =
      (1/2:ℝ)*(corr q S a x)^2+(1/2:ℝ)*(corr q S b x)^2 := by
    rw [response_eq q S signs a b 1 (Or.inl rfl),response_eq q S signs a b (-1) (Or.inr rfl)]
    ring
  rw [show (fun x ↦ _+_)=_ from funext elem,mix]
  ring

private theorem prob_mask (μ : Law X) (A : Finset X) :
    μ.avg (fun x ↦ if x∈A then (1:ℝ) else 0)= μ.prob A := by
  simp [Law.avg,Law.prob,mul_ite,←sum_filter]

theorem energy_le (signs : ∀ x y,S x y=1 ∨ S x y= -1) (a b : X) (s : ℝ) :
    energy p q S a b s ≤ (q.prob (fiber S a b s))^2 := by
  let A := fiber S a b s
  let f (x : X) (y : Y) := if y∈A then S x y*S a y else 0
  let e (y : Y) : ℝ := if y∈A then 1 else 0
  have bounds (x : X) (y : Y) : -e y ≤ f x y ∧ f x y ≤ e y := by
    by_cases hy:y∈A <;> rcases signs x y with k|k <;> rcases signs a y with h|h <;>
      norm_num [f,e,hy,h,k]
  have upper (x : X) : response q S a b s x ≤ q.prob A :=
    (q.mono (fun y ↦ (bounds x y).2)).trans_eq (prob_mask q A)
  have lower (x : X) : -q.prob A ≤ response q S a b s x := by
    calc _ = (-1)*q.avg e := by rw [show q.avg e=q.prob A from prob_mask q A]; ring
         _ = q.avg (fun y ↦ (-1)*e y) := (q.scale ..).symm
         _ ≤ _ := q.mono (fun y ↦ by simpa using (bounds x y).1)
  calc _ ≤ p.avg (fun _ ↦ (q.prob A)^2) := p.mono (fun x ↦ by
         nlinarith [mul_nonneg (sub_nonneg.mpr (upper x)) (show 0≤q.prob A+response q S a b s x by linarith [lower x])])
       _ = _ := p.const _

/-- If every branch of probability at least 1/4 has squared normalized
response at most u, then u ≥ 3F / (2(1+F)), where F is the global mean
squared row correlation. This estimate requires no flatness. -/
theorem large_branch_bound (signs : ∀ x y,S x y=1 ∨ S x y= -1)
    (u : ℝ) (up : 0≤u)
    (bounded : ∀ a b s,(s=1 ∨ s= -1) → 1/4≤q.prob (fiber S a b s) →
      energy p q S a b s ≤ u*(q.prob (fiber S a b s))^2) :
    3*fourth p q S ≤ 2*u*(1+fourth p q S) := by
  let R (a : X) := p.avg (fun x ↦ (corr q S a x)^2)
  have pairBound (a b : X) : R a+R b ≤ u+(u+1/2)*(corr q S a b)^2 := by
    let c := corr q S a b
    let mp := q.prob (fiber S a b 1)
    let mm := q.prob (fiber S a b (-1))
    let ep := energy p q S a b 1
    let em := energy p q S a b (-1)
    have pEq : mp=(1+c)/2 := by simpa [mp,c] using mass_eq q S signs a b 1 (Or.inl rfl)
    have mEq : mm=(1-c)/2 := by simpa [mm,c,sub_eq_add_neg] using mass_eq q S signs a b (-1) (Or.inr rfl)
    have capP : 0≤mp := sum_nonneg (fun y _ ↦ q.nonneg y)
    have capM : 0≤mm := sum_nonneg (fun y _ ↦ q.nonneg y)
    have sumE : ep+em=(R a+R b)/2 := siblings p q S signs a b
    have sqM : mp^2+mm^2=(1+c^2)/2 := by rw [pEq,mEq]; ring
    have posP := mul_nonneg up (sq_nonneg mp)
    have posM := mul_nonneg up (sq_nonneg mm)
    change R a+R b ≤ u+(u+1/2)*c^2
    suffices h : ep+em≤u*(mp^2+mm^2)+c^2/4 by rw [sumE,sqM] at h; linarith
    by_cases hp:1/4≤mp
    · have lp : ep≤u*mp^2 := bounded a b 1 (Or.inl rfl) hp
      by_cases hm:1/4≤mm
      · have lm : em≤u*mm^2 := bounded a b (-1) (Or.inr rfl) hm
        nlinarith [sq_nonneg c]
      · have sm : em≤mm^2 := energy_le p q S signs a b (-1)
        have sqle := mul_self_le_mul_self capM (show mm≤c/2 by linarith)
        nlinarith
    · have hm : 1/4≤mm := by linarith
      have lm : em≤u*mm^2 := bounded a b (-1) (Or.inr rfl) hm
      have sp : ep≤mp^2 := energy_le p q S signs a b 1
      have sqle := mul_self_le_mul_self capP (show mp≤ -c/2 by linarith)
      nlinarith
  let F := fourth p q S
  have total : p.avg R=F := rfl
  have each (a : X) : R a+F≤u+(u+1/2)*R a := by
    have h := p.mono (pairBound a)
    rw [avg_add,p.const,total,avg_add,p.const,Law.scale] at h
    exact h
  have h := p.mono each
  rw [avg_add,total,p.const,avg_add,p.const,Law.scale,total] at h
  change 3*F≤2*u*(1+F)
  linarith [h]


def applyTable (f : Y → ℝ) (x : X) := q.avg (fun y ↦ S x y*f y)
private def dot (μ : Law X) (f g : X → ℝ) := μ.avg (fun x ↦ f x*g x)

private theorem adjoint (u : X → ℝ) (f : Y → ℝ) :
    dot p u (applyTable q S f) = dot q (applyTable p (fun y x ↦ S x y) u) f := by
  unfold dot applyTable
  calc _ = p.avg (fun x ↦ q.avg (fun y ↦ u x*(S x y*f y))) := by simp_rw [Law.scale]
       _ = q.avg (fun y ↦ p.avg (fun x ↦ f y*(S x y*u x))) := by
            rw [Law.swap]; congr 1; funext y; congr 1; funext x; ring
       _ = _ := by simp_rw [Law.scale]; congr 1; funext y; ring

private theorem flat_cubic {v₀ : ℝ} (flat : Flat p q S v₀) (f : Y → ℝ) (x : X) :
    applyTable q S (applyTable p (fun y x ↦ S x y) (applyTable q S f)) x =
      v₀*applyTable q S f x := by
  let z := applyTable q S f
  calc _ = q.avg (fun y ↦ p.avg (fun a ↦ z a*(S a y*S x y))) := by
            unfold applyTable
            congr 1; funext y; rw [←Law.scale]; congr 1; funext a
            unfold z applyTable; ring
       _ = p.avg (fun a ↦ corr q S x a*z a) := by
            rw [Law.swap]; simp only [Law.scale]; congr 1; funext a; unfold corr; ring
       _ = p.avg (fun a ↦ q.avg (fun y ↦ f y*(S a y*corr q S x a))) := by
            congr 1; funext a; unfold z applyTable
            rw [←Law.scale]; congr 1; funext y; ring
       _ = v₀*applyTable q S f x := by
            rw [Law.swap]; simp only [Law.scale,flat]
            unfold applyTable; rw [←Law.scale]; congr 1; funext y; rw [flat x y]; ring

theorem flat_upper {v₀ : ℝ} (vp : 0<v₀) (flat : Flat p q S v₀) (f : Y → ℝ) :
    p.avg (fun x ↦ (applyTable q S f x)^2) ≤ v₀*q.avg (fun y ↦ (f y)^2) := by
  let u := applyTable q S f
  let v := applyTable p (fun y x ↦ S x y) u
  let U := p.avg (fun x ↦ (u x)^2)
  let V := q.avg (fun y ↦ (v y)^2)
  let F := q.avg (fun y ↦ (f y)^2)
  have cross : q.avg (fun y ↦ v y*f y)=U := (adjoint p q S u f).symm.trans (by
    unfold dot U; congr 1; funext x; simp [u,pow_two])
  have second : V=v₀*U := by
    calc V = dot q v v := by unfold V dot; congr 1; funext y; ring
         _ = dot p u (applyTable q S v) := (adjoint p q S u v).symm
         _ = v₀*U := by
           unfold dot U; rw [←Law.scale]; congr 1; funext x
           have sv : applyTable q S v x = v₀*u x := flat_cubic p q S flat f x
           rw [sv]; ring
  have pos := q.pos (fun y ↦ sq_nonneg (v₀*f y-v y))
  have eqn : q.avg (fun y ↦ (v₀*f y-v y)^2) = v₀^2*F-2*v₀*U+V := by
    have id (y : Y) : (v₀*f y-v y)^2 =
        (v₀^2*(f y)^2+(-2*v₀)*(v y*f y))+(v y)^2 := by ring
    rw [show (fun y ↦ (v₀*f y-v y)^2)=_ from funext id,avg_add,mix,cross]
    change _ = v₀^2*F-2*v₀*U+V
    unfold F V; ring
  rw [eqn,second] at pos
  change U≤v₀*F
  exact (le_of_mul_le_mul_left (a:=v₀) (by nlinarith [pos] : v₀*U ≤ v₀*(v₀*F)) vp)

/-- No column restriction of mass m can yield a squared singular value
above v₀/m. In a flat sign table branch_mode attains this ceiling on each
positive-mass answer of one agreement test. -/
theorem restriction_upper {v₀ : ℝ} (vp : 0<v₀) (flat : Flat p q S v₀)
    (B : Finset Y) (hm : 0<q.prob B) (f : Y → ℝ) :
    q.prob B * p.avg (fun x ↦ (applyTable (q.condition B hm) S f x)^2) ≤
      v₀*(q.condition B hm).avg (fun y ↦ (f y)^2) := by
  let m := q.prob B
  let w (y : Y) := if y∈B then f y else 0
  have eqn (x : X) : applyTable q S w x=m*applyTable (q.condition B hm) S f x := by
    unfold applyTable; rw [show m=q.prob B from rfl,maskAvg]
    congr 1; funext y; by_cases hy:y∈B <;> simp [w,hy]
  have lifted : q.avg (fun y ↦ (w y)^2)=m*(q.condition B hm).avg (fun y ↦ (f y)^2) := by
    rw [show m=q.prob B from rfl,maskAvg]
    congr 1; funext y; by_cases hy:y∈B <;> simp [w,hy]
  have h := flat_upper p q S vp flat w
  simp_rw [eqn,mul_pow] at h
  rw [Law.scale,lifted] at h
  apply le_of_mul_le_mul_left (a:=m) _ hm
  change m*(m*_ ) ≤ m*_
  nlinarith [h]


/-- For every sign table, one answer of some physical row comparison
has probability at least 1/4 and a unit sign test vector whose squared
output norm is at least 3/(2(r+1)), where r is its real rank. On a
row-balanced table centered_anchor says the test vector is centered. -/
theorem rank_branch (signs : ∀ x y,S x y=1 ∨ S x y= -1) :
    ∃ a b s,(s=1 ∨ s= -1) ∧ ∃ h:1/4≤q.prob (fiber S a b s),
      3 ≤ 2*((Matrix.rank (S : Matrix X Y ℝ):ℝ)+1) *
        p.avg (fun x ↦ ((q.condition _ (by linarith : 0<q.prob (fiber S a b s))).avg
          (fun y ↦ S x y*S a y))^2) := by
  have inh : Nonempty X := by
    by_contra! h
    letI : IsEmpty X := ⟨fun x ↦ h ⟨x⟩⟩
    have := p.total
    simp at this
  let a₀ : X := Classical.choice inh
  let state := X×X×Bool
  let sgn (i : Bool) : ℝ := if i then 1 else -1
  let mass (z : state) := q.prob (fiber S z.1 z.2.1 (sgn z.2.2))
  let E (z : state) := energy p q S z.1 z.2.1 (sgn z.2.2)
  let ratio (z : state) := E z/(mass z)^2
  let good := univ.filter (fun z : state ↦ 1/4≤mass z)
  have self : corr q S a₀ a₀=1 := by
    calc _ = q.avg (fun _ ↦ 1) := by
              unfold corr; congr 1; funext y; rcases signs a₀ y with h|h <;> simp [h]
         _ = _ := q.const _
  have has : good.Nonempty := by
    refine ⟨(a₀,a₀,true),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (1:ℝ)/4≤q.prob (fiber S a₀ a₀ 1)
    rw [mass_eq q S signs a₀ a₀ 1 (Or.inl rfl),self]
    norm_num
  obtain ⟨z,inZ,best⟩ := exists_max_image good ratio has
  let u := ratio z
  have up : 0≤u := div_nonneg (p.pos (fun _ ↦ sq_nonneg _)) (sq_nonneg _)
  have allBound (a b : X) (s : ℝ) (hs:s=1 ∨ s= -1) (hm:1/4≤q.prob (fiber S a b s)) :
      energy p q S a b s ≤ u*(q.prob (fiber S a b s))^2 := by
    obtain ⟨i,hi⟩ : ∃ i:Bool,sgn i=s := by rcases hs with rfl|rfl; exact ⟨true,rfl⟩; exact ⟨false,rfl⟩
    let w : state := (a,b,i)
    have wm : mass w=q.prob (fiber S a b s) := by simp [mass,w,hi]
    have we : E w=energy p q S a b s := by simp [E,w,hi]
    have mpos : 0 < (mass w)^2 := sq_pos_of_pos (by rw [wm]; linarith)
    have ord := best w (mem_filter.mpr ⟨mem_univ _,wm ▸ hm⟩)
    have bd := (div_le_iff₀ mpos).mp ord
    rwa [wm,we] at bd
  let F := fourth p q S
  let r : ℝ := Matrix.rank (S : Matrix X Y ℝ)
  have cmp : 3*F ≤ 2*u*(1+F) := large_branch_bound p q S signs u up allBound
  have orig := FourCycleSampling.sign_energy (S : Matrix X Y ℝ)
    (fun x y ↦ sq_eq_one_iff.mpr (signs x y)) p.weight q.weight p.nonneg q.nonneg p.total q.total
  have same : FourCycleSampling.energy S p.weight q.weight=F := by
    unfold F fourth corr Law.avg FourCycleSampling.energy
    congr 1; funext a; congr 1; congr 1; funext b; congr 1; congr 1; congr 1; funext y; ring
  rw [same] at orig
  change 1≤r*F at orig
  have fp : 0<F := by
    have rp : 0≤r := Nat.cast_nonneg _
    by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos rp h]
  have goal : 3≤2*(r+1)*u := by
    apply le_of_mul_le_mul_left (a:=F) _ fp
    have more := mul_le_mul_of_nonneg_right orig (show 0≤2*u by positivity)
    nlinarith [cmp,more]
  have hm : 1/4≤mass z := (mem_filter.mp inZ).2
  have mp : 0<mass z := by linarith
  have sg : sgn z.2.2=1 ∨ sgn z.2.2= -1 := by cases z.2.2 <;> simp [sgn]
  refine ⟨z.1,z.2.1,sgn z.2.2,sg,hm,?_⟩
  suffices eqn : p.avg (fun x ↦ ((q.condition _ mp).avg (fun y ↦ S x y*S z.1 y))^2)=u by
    rw [eqn]; exact goal
  apply (eq_div_iff (sq_pos_of_pos mp).ne').mpr
  rw [mul_comm,←Law.scale]; unfold E energy
  congr 1; funext x
  rw [←mul_pow,conditioned_response]

end
end LogRank.FlatDisagreementMode
