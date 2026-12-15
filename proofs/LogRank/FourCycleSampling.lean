import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

/-! Sampling an actual row and column of a rank-r real sign matrix splits
the table into four response rectangles. For any product probability law
p × q, some positive-mass response rectangle has absolute conditional
sign bias at least 1/r. A possibly different response rectangle has
absolute signed mass at least 1/(4r). Signed mass retains the factor
p(x) q(y) at each entry. Dividing by the cell mass gives its conditional
bias.

The reciprocal-rank factor comes from Cauchy–Schwarz on the nonzero
eigenvalues of the weighted Gram matrix. Equal nonzero eigenvalues give
equality at that step. The results below cover arbitrary finite sign
matrices and product laws, including laws with zero-weight labels. -/

namespace LogRank.FourCycleSampling

open Finset Matrix
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem trace_bound (G : Matrix X X ℝ) (herm : G.IsHermitian) :
    G.trace^2 ≤ (G.rank:ℝ)*(G*G).trace := by
  classical
  let U : Matrix X X ℝ := herm.eigenvectorUnitary
  let D : Matrix X X ℝ := diagonal herm.eigenvalues
  have diag : G=U*D*star U := herm.spectral_theorem
  have unit : star U*U=1 := unitary.coe_star_mul_self herm.eigenvectorUnitary
  have tr (A : Matrix X X ℝ) : (U*A*star U).trace=A.trace := by
    rw [Matrix.trace_mul_cycle,unit,one_mul]
  have first : G.trace=∑ i,herm.eigenvalues i := (congrArg Matrix.trace diag).trans ((tr D).trans (trace_diagonal _))
  have second : (G*G).trace=∑ i,(herm.eigenvalues i)^2 := by
    have gg : G*G=U*(D*D)*star U := by
      calc G*G = (U*D*star U)*(U*D*star U) := congrArg₂ (·*·) diag diag
           _ = U*(D*(star U*U)*D)*star U := by simp only [Matrix.mul_assoc]
           _ = U*(D*D)*star U := by rw [unit,mul_one]
    rw [gg,tr]
    simp [D,diagonal_mul_diagonal,trace_diagonal,pow_two]
  let J := univ.filter (fun i ↦ herm.eigenvalues i≠0)
  have restricted (f : ℝ→ℝ) (zero : f 0=0) :
      ∑ i∈J,f (herm.eigenvalues i)=∑ i,f (herm.eigenvalues i) := by
    apply sum_subset (subset_univ _)
    intro i _ out
    have z : herm.eigenvalues i=0 := by simpa [J] using out
    rw [z,zero]
  have size : J.card=G.rank := by
    rw [herm.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have bd := sq_sum_le_card_mul_sum_sq (s:=J) (f:=herm.eigenvalues)
  have firstSum : (∑ i∈J,herm.eigenvalues i) = ∑ i,herm.eigenvalues i := restricted id rfl
  rw [size,firstSum,restricted (fun z ↦ z^2) (by norm_num)] at bd
  rw [first,second]
  exact bd

/-- The squared Frobenius norm controls four-cycle energy through real rank. -/
theorem gram_energy (A : Matrix X Y ℝ) :
    (∑ x,∑ y,(A x y)^2)^2 ≤ (A.rank:ℝ)*∑ x,∑ a,(∑ y,A x y*A a y)^2 := by
  classical
  let G := A*A.transpose
  have symmetric : G.IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_mul_conjTranspose_self A
  have tr : G.trace=∑ x,∑ y,(A x y)^2 := by simp [G,trace,Matrix.mul_apply,pow_two]
  have tr2 : (G*G).trace=∑ x,∑ a,(∑ y,A x y*A a y)^2 := by
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro a _
    change (∑ y,A x y*A a y)*(∑ y,A a y*A x y)=_
    rw [show (∑ y,A a y*A x y)=(∑ y,A x y*A a y) from sum_congr rfl (fun _ _ ↦ mul_comm ..),pow_two]
  have bd := trace_bound G symmetric
  rw [tr,tr2] at bd
  apply bd.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Matrix.rank_mul_le_left A A.transpose

/-- Weighted four-cycle energy. Each copy of a row is independently
weighted by p and each column by q. -/
def energy (S : Matrix X Y ℝ) (p : X→ℝ) (q : Y→ℝ) :=
  ∑ x,p x*∑ a,p a*(∑ y,q y*S x y*S a y)^2

/-- For every product law the four-cycle sign has expectation at least
the reciprocal of the real rank. We state the product form to include
all finite types without conventions about reciprocals. -/
theorem sign_energy (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1)
    (p : X→ℝ) (q : Y→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ y,0≤q y)
    (pLaw : ∑ x,p x=1) (qLaw : ∑ y,q y=1) : 1 ≤ (S.rank:ℝ)*energy S p q := by
  classical
  let A := diagonal (fun x ↦ Real.sqrt (p x))*S*diagonal (fun y ↦ Real.sqrt (q y))
  have entry (x : X) (y : Y) : A x y=Real.sqrt (p x)*S x y*Real.sqrt (q y) := by simp [A]
  have normSq (x : X) (y : Y) : (A x y)^2=p x*q y := by
    rw [entry,mul_pow,mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hq _),signs,mul_one]
  have unit : ∑ x,∑ y,(A x y)^2=1 := by
    simp_rw [normSq,←mul_sum,qLaw,mul_one,pLaw]
  have corr (x a : X) : (∑ y,A x y*A a y)=
      Real.sqrt (p x)*Real.sqrt (p a)*(∑ y,q y*S x y*S a y) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [entry,entry,←Real.sq_sqrt (hq y)]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  have eqn : (∑ x,∑ a,(∑ y,A x y*A a y)^2)=energy S p q := by
    unfold energy
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    rw [corr,mul_pow,mul_pow,Real.sq_sqrt (hp x),Real.sq_sqrt (hp a),mul_assoc]
  have approx := gram_energy A
  rw [unit,one_pow,eqn] at approx
  apply approx.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun x _ ↦ mul_nonneg (hp x)
    (sum_nonneg (fun a _ ↦ mul_nonneg (hp a) (sq_nonneg _)))))
  have r : A.rank≤S.rank := (Matrix.rank_mul_le_left (diagonal (fun x ↦ Real.sqrt (p x))*S) _).trans
    (Matrix.rank_mul_le_right _ S)
  exact_mod_cast r

/-- Signed correlation with the product of the two anchor responses. -/
def score (S : Matrix X Y ℝ) (p : X→ℝ) (q : Y→ℝ) (a : X) (b : Y) :=
  ∑ x,p x*(S x b*S a b*(∑ y,q y*S x y*S a y))

theorem average_score (S : Matrix X Y ℝ) (p : X→ℝ) (q : Y→ℝ) :
    ∑ a,p a*(∑ b,q b*score S p q a b) = energy S p q := by
  let C (x a : X) := ∑ y,q y*S x y*S a y
  unfold energy score
  change (∑ a,p a*∑ b,q b*∑ x,p x*(S x b*S a b*C x a))=∑ x,p x*∑ a,p a*(C x a)^2
  simp_rw [mul_sum]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a _
  calc (∑ b,p a*(q b*(p x*(S x b*S a b*C x a)))) =
      ∑ b,(p x*(p a*C x a))*(q b*S x b*S a b) := sum_congr rfl (fun _ _ ↦ by ring)
       _ = _ := by rw [←mul_sum]; change p x*(p a*C x a)*C x a=p x*(p a*(C x a)^2); ring

private theorem inhabited_law {Z : Type*} [Fintype Z] (p : Z→ℝ) (law : ∑ z,p z=1) : Nonempty Z := by
  by_contra! h
  letI : IsEmpty Z := ⟨fun z ↦ h ⟨z⟩⟩
  simp at law

/-- Some pair of anchors has sign-adjusted response correlation at least 1/r. -/
theorem good_anchors (S : Matrix X Y ℝ) (signs : ∀ x y,(S x y)^2=1)
    (p : X→ℝ) (q : Y→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ y,0≤q y)
    (pLaw : ∑ x,p x=1) (qLaw : ∑ y,q y=1) :
    ∃ a b,1 ≤ (S.rank:ℝ)*score S p q a b := by
  classical
  letI := inhabited_law p pLaw
  letI := inhabited_law q qLaw
  obtain ⟨⟨a,b⟩,_,maxi⟩ := exists_max_image (univ : Finset (X×Y)) (fun z ↦ score S p q z.1 z.2) univ_nonempty
  have each (x : X) (y : Y) : score S p q x y≤score S p q a b := maxi (x,y) (mem_univ _)
  refine ⟨a,b,(sign_energy S signs p q hp hq pLaw qLaw).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←average_score]
  calc _ ≤ ∑ x,p x*(∑ y,q y*score S p q a b) := sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left (each x y) (hq y))) (hp x))
       _ = _ := by simp only [←sum_mul,qLaw,pLaw,one_mul]

/-- The two raw responses to an actual column b and an actual row a. -/
def pattern (S : Matrix X Y ℝ) (a : X) (b : Y) (z : X×Y) : Bool×Bool :=
  (decide (S z.1 b=1),decide (S a z.2=1))

def cell (S : Matrix X Y ℝ) (a : X) (b : Y) (t : Bool×Bool) :=
  univ.filter (fun z ↦ pattern S a b z=t)

def mass (S : Matrix X Y ℝ) (p : X→ℝ) (q : Y→ℝ) (a : X) (b : Y) (t : Bool×Bool) :=
  ∑ z∈cell S a b t,p z.1*q z.2

def charge (S : Matrix X Y ℝ) (p : X→ℝ) (q : Y→ℝ) (a : X) (b : Y) (t : Bool×Bool) :=
  ∑ z∈cell S a b t,p z.1*q z.2*S z.1 z.2

private def value (b : Bool) : ℝ := if b then 1 else -1

private theorem read_sign {s : ℝ} (sg : s^2=1) : value (decide (s=1))=s := by
  rcases sq_eq_one_iff.mp sg with h|h <;> rw [h] <;> norm_num [value]

private theorem partition (S : Matrix X Y ℝ) (a : X) (b : Y) (W : X×Y→ℝ) :
    ∑ t,∑ z∈cell S a b t,W z = ∑ z,W z := by
  classical
  exact sum_fiberwise_of_maps_to (fun z _ ↦ mem_univ (pattern S a b z)) _

private theorem score_le (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1) (p : X→ℝ) (q : Y→ℝ)
    (a : X) (b : Y) : score S p q a b ≤ ∑ t,|charge S p q a b t| := by
  let W (z : X×Y) := p z.1*q z.2*S z.1 z.2
  let c (t : Bool×Bool) := value t.1*value t.2*S a b
  have phase (z : X×Y) : c (pattern S a b z) = S z.1 b*S a z.2*S a b := by
    simp only [c,pattern,read_sign (sg ..)]
  have rewrite_score : score S p q a b = ∑ z,c (pattern S a b z)*W z := by
    rw [Fintype.sum_prod_type]
    unfold score
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [phase]
    dsimp [W]
    ring
  rw [rewrite_score,←partition S a b]
  apply sum_le_sum
  intro t _
  have eqn : ∑ z∈cell S a b t,c (pattern S a b z)*W z=c t*charge S p q a b t := by
    rw [charge,mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [(mem_filter.mp hz).2]
  rw [eqn]
  have ac : |c t|=1 := by
    rcases t with ⟨u,v⟩
    rcases sq_eq_one_iff.mp (sg a b) with e|e <;> cases u <;> cases v <;> norm_num [c,value,e]
  exact (le_abs_self _).trans_eq (by rw [abs_mul,ac,one_mul])

/-- Some response rectangle carries at least 1/(4r) signed mass in
absolute value. Its probability and its absolute conditional bias
are each at least 1/(4r). -/
theorem cell_charge (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1)
    (p : X→ℝ) (q : Y→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ y,0≤q y)
    (pLaw : ∑ x,p x=1) (qLaw : ∑ y,q y=1) :
    ∃ a b t,1≤4*(S.rank:ℝ)*|charge S p q a b t| := by
  classical
  obtain ⟨a,b,good⟩ := good_anchors S sg p q hp hq pLaw qLaw
  obtain ⟨t,_,maxi⟩ := exists_max_image (univ : Finset (Bool×Bool)) (fun u ↦ |charge S p q a b u|) univ_nonempty
  refine ⟨a,b,t,good.trans ?_⟩
  calc (S.rank:ℝ)*score S p q a b ≤ (S.rank:ℝ)*∑ u,|charge S p q a b u| :=
        mul_le_mul_of_nonneg_left (score_le S sg p q a b) (by positivity)
       _ ≤ (S.rank:ℝ)*∑ _u : Bool×Bool,|charge S p q a b t| := by
         exact mul_le_mul_of_nonneg_left (sum_le_sum maxi) (by positivity)
       _ = _ := by simp; ring

/-- In some positive-mass response rectangle the absolute conditional
sign bias is at least 1/r. The multiplication form avoids division. -/
theorem cell_bias (S : Matrix X Y ℝ) (sg : ∀ x y,(S x y)^2=1)
    (p : X→ℝ) (q : Y→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ y,0≤q y)
    (pLaw : ∑ x,p x=1) (qLaw : ∑ y,q y=1) :
    ∃ a b t,0<mass S p q a b t ∧ mass S p q a b t≤(S.rank:ℝ)*|charge S p q a b t| := by
  classical
  obtain ⟨a,b,good⟩ := good_anchors S sg p q hp hq pLaw qLaw
  let μ := mass S p q a b
  let c := charge S p q a b
  have total : ∑ t,μ t=1 := by
    unfold μ mass
    rw [partition,Fintype.sum_prod_type]
    simp only [←mul_sum,qLaw,mul_one,pLaw]
  have abs_le (t : Bool×Bool) : |c t|≤μ t := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro z _
    have unit : |S z.1 z.2|=1 := by rcases sq_eq_one_iff.mp (sg z.1 z.2) with h|h <;> simp [h]
    rw [abs_mul,unit,mul_one,abs_of_nonneg (mul_nonneg (hp _) (hq _))]
  have somePos : ∃ t,0<μ t := by
    by_contra! h
    have h0 : ∑ t,μ t≤0 := sum_nonpos (fun t _ ↦ h t)
    linarith
  obtain ⟨u,live⟩ := somePos
  refine ⟨a,b,?_⟩
  change ∃ t,0<μ t ∧ μ t≤(S.rank:ℝ)*|c t|
  by_contra! fail
  have small (t : Bool×Bool) : (S.rank:ℝ)*|c t|≤μ t := by
    by_cases pos : 0<μ t
    · exact (fail t pos).le
    · have z : |c t|=0 := le_antisymm ((abs_le t).trans (le_of_not_gt pos)) (abs_nonneg _)
      rw [z,mul_zero]
      exact (abs_nonneg _).trans (abs_le t)
  have strict := sum_lt_sum (s:=univ) (fun t _ ↦ small t) ⟨u,mem_univ _,fail u live⟩
  have lower := good.trans (mul_le_mul_of_nonneg_left (score_le S sg p q a b) (by positivity))
  rw [←mul_sum,total] at strict
  exact (not_lt_of_ge lower) strict

end
end LogRank.FourCycleSampling
