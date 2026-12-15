import proofs.LogRank.CrossedCubeMoments
import proofs.LogRank.HigherSignMoments

/-! Minimum support of polynomials of bounded degree on the real Boolean
cube, with applications to both orientations of the crossed lookup. -/

namespace LogRank.CubePolynomialDistance

open Finset Matrix Submodule
open CubeMomentSharpness HigherSignMoments CrossedCubeMoments

noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

private def slice {n : ℕ} (b : Bool) : (Word (n+1)→ℝ) →ₗ[ℝ] (Word n→ℝ) where
  toFun f := fun x ↦ f (Fin.cons b x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The degree filtration indexed by strict degree: index zero contains
only the zero polynomial. Each first difference lowers the degree. -/
private def filtration : (n k : ℕ) → Submodule ℝ (Word n→ℝ)
  | _, 0 => ⊥
  | 0, _+1 => ⊤
  | n+1, k+1 => (filtration n (k+1)).comap (slice false) ⊓
      (filtration n (k+1)).comap (slice true) ⊓ (filtration n k).comap (slice true - slice false)

/-- Real cube functions of degree at most d in the finite-difference filtration. -/
def degree (n d : ℕ) := filtration n (d+1)

private theorem step (n k : ℕ) : filtration n k ≤ filtration n (k+1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [filtration]
  | succ n ih =>
    cases k with
    | zero => exact bot_le
    | succ k =>
      intro f h
      exact ⟨⟨ih _ h.1.1,ih _ h.1.2⟩,ih _ h.2⟩

private theorem one_mem (n : ℕ) : (1 : Word n→ℝ) ∈ degree n 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨⟨ih,ih⟩,?_⟩
    change (slice true (1:Word (n+1)→ℝ)-slice false 1) ∈ filtration n 0
    rw [filtration,Submodule.mem_bot]
    funext x
    change (1:ℝ)-1=0
    ring

private theorem times_coordinate {n k : ℕ} (i : Fin n) (g : Bool→ℝ) {f : Word n→ℝ}
    (hf : f∈filtration n k) : (fun x ↦ g (x i)*f x)∈filtration n (k+1) := by
  induction n generalizing k with
  | zero => exact i.elim0
  | succ n ih =>
    cases k with
    | zero =>
      have eqn : f=0 := hf
      simp only [eqn,Pi.zero_apply,mul_zero]
      exact (filtration (n+1) 1).zero_mem
    | succ k =>
      have hf0 := hf.1.1
      have hf1 := hf.1.2
      have hdiff := hf.2
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · refine ⟨⟨step _ _ ((filtration n (k+1)).smul_mem (g false) hf0),
          step _ _ ((filtration n (k+1)).smul_mem (g true) hf1)⟩,?_⟩
        exact (filtration n (k+1)).sub_mem ((filtration n (k+1)).smul_mem (g true) hf1)
          ((filtration n (k+1)).smul_mem (g false) hf0)
      · refine ⟨⟨ih j hf0,ih j hf1⟩,?_⟩
        have h := ih j hdiff
        change (fun x : Word n ↦ g (x j)*f (Fin.cons true x)-g (x j)*f (Fin.cons false x)) ∈ filtration n (k+1)
        simpa only [mul_sub] using (show (fun x : Word n ↦ g (x j)*(f (Fin.cons true x)-f (Fin.cons false x)))∈filtration n (k+1) from h)

/-- Each factor reads one bit, according to an arbitrary real-valued
one-bit function. Coordinates may repeat and factors may be constant. -/
theorem products_mem (n d : ℕ) (w : Fin d→Fin n) (g : Fin d→Bool→ℝ) :
    (fun x : Word n ↦ ∏ j,g j (x (w j)))∈degree n d := by
  induction d with
  | zero => simpa using one_mem n
  | succ d ih =>
    simp only [Fin.prod_univ_succ]
    exact times_coordinate (w 0) (g 0) (ih (fun j ↦ w j.succ) (fun j ↦ g j.succ))

open scoped Classical in
def weight {n : ℕ} (f : Word n→ℝ) := (univ.filter (fun x ↦ f x≠0)).card

private theorem indicator_sum {n : ℕ} (f : Word n→ℝ) :
    weight f = ∑ x, if f x≠0 then (1 : ℕ) else 0 := by
  classical
  simp only [weight,Finset.sum_boole,Nat.cast_id]

private theorem weight_split {n : ℕ} (f : Word (n+1)→ℝ) :
    weight f = weight (slice false f) + weight (slice true f) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
  rw [indicator_sum,indicator_sum,indicator_sum]
  rw [←e.sum_comp (fun x ↦ if f x≠0 then (1:ℕ) else 0),Fintype.sum_prod_type,Fintype.sum_bool]
  exact Nat.add_comm _ _

private theorem weight_diff {n : ℕ} (f g : Word n→ℝ) : weight (f-g)≤weight f+weight g := by
  classical
  rw [indicator_sum,indicator_sum,indicator_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hf:f x=0 <;> by_cases hg:g x=0 <;> simp [hf,hg,Pi.sub_apply]
  split <;> omega

private theorem weight_pos {n : ℕ} {f : Word n→ℝ} (h : f≠0) : 0<weight f := by
  classical
  apply card_pos.mpr
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

/-- A nonzero real cube polynomial of degree at most d is nonzero at
at least 2^(n-d) distinct Boolean words, with truncated subtraction. -/
theorem distance {n d : ℕ} {f : Word n→ℝ} (hf : f∈degree n d) (hne : f≠0) :
    2^(n-d)≤weight f := by
  induction n generalizing d with
  | zero => simpa using weight_pos hne
  | succ n ih =>
    by_cases large : n+1≤d
    · simpa [Nat.sub_eq_zero_of_le large] using weight_pos hne
    have h0 : slice false f∈degree n d := hf.1.1
    have h1 : slice true f∈degree n d := hf.1.2
    have diff : slice true f-slice false f∈filtration n d := hf.2
    by_cases same : slice true f=slice false f
    · have nz : slice false f≠0 := by
        intro z
        have full := weight_pos hne
        rw [weight_split,same,z] at full
        simp [weight] at full
      have lower := ih h0 nz
      rw [weight_split,same,show n+1-d=(n-d)+1 by omega,pow_succ]
      omega
    · have nz := sub_ne_zero.mpr same
      cases d with
      | zero => exact False.elim (nz (by simpa only [filtration,mem_bot] using diff))
      | succ d =>
        have lower := ih (d:=d) diff nz
        rw [weight_split,Nat.succ_sub_succ_eq_sub]
        exact lower.trans ((weight_diff _ _).trans_eq (Nat.add_comm _ _))
 

/-- A slice of a crossed product-space vector at a publicly fixed column index. -/
theorem crossed_slice {n d : ℕ} {f : Word n × Fin n → ℝ}
    (hf : f∈productSpace (crossed (Fin n)) d) (j : Fin n) :
    (fun x ↦ f (x,j))∈degree n d := by
  let ev : (Word n × Fin n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
    { toFun := fun v x ↦ v (x,j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  suffices productSpace (crossed (Fin n)) d ≤ (degree n d).comap ev from this hf
  apply span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact products_mem n d (fun t ↦ (w t).1) (fun t b ↦ sign b * sign ((w t).2 j))

/-- The transpose has the same slice guarantee on its fixed-index fibers. -/
theorem crossed_transpose_slice {n d : ℕ} {f : Fin n × Word n → ℝ}
    (hf : f∈productSpace (crossed (Fin n)).transpose d) (j : Fin n) :
    (fun x ↦ f (j,x))∈degree n d := by
  let ev : (Fin n × Word n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
    { toFun := fun v x ↦ v (j,x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  suffices productSpace (crossed (Fin n)).transpose d ≤ (degree n d).comap ev from this hf
  apply span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact products_mem n d (fun t ↦ (w t).2) (fun t b ↦ sign ((w t).1 j) * sign b)

def ones {n : ℕ} (x : Word n) : Finset (Fin n) := univ.filter (fun i ↦ x i = true)

private theorem mono_mem {n : ℕ} (S : Finset (Fin n)) :
    BooleanMomentSpace.mono ones S∈degree n S.card := by
  induction S using Finset.induction_on with
  | empty => simpa using one_mem n
  | @insert i S outside ih =>
    rw [card_insert_of_not_mem outside]
    have eqn : BooleanMomentSpace.mono ones (insert i S) =
        fun x : Word n ↦ (if x i then (1:ℝ) else 0)*BooleanMomentSpace.mono ones S x := by
      funext x
      by_cases h:S⊆ones x <;> cases e:x i <;>
        simp [BooleanMomentSpace.mono,insert_subset_iff,h,ones,e] at *
    rw [eqn]
    exact times_coordinate i (fun b ↦ if b then 1 else 0) ih

/-- The ordinary square-free Boolean monomial evaluation space satisfies
the finite-difference degree bound. -/
theorem boolean_degree_le (n d : ℕ) : BooleanMomentSpace.degreeSpace (ones (n:=n)) d ≤ degree n d := by
  apply span_le.mpr
  rintro _ ⟨S,le,rfl⟩
  induction d,le using Nat.le_induction with
  | base => exact mono_mem S
  | succ k _ ih => exact step _ _ ih

theorem boolean_distance {n d : ℕ} {f : Word n→ℝ}
    (hf : f∈BooleanMomentSpace.degreeSpace ones d) (hne : f≠0) : 2^(n-d)≤weight f :=
  distance (boolean_degree_le n d hf) hne

end
end LogRank.CubePolynomialDistance
