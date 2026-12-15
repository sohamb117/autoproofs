import proofs.Antihydra.OrbitWindow
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Antihydra.OrbitWindow
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1200000

/-- The exact instance of Schlickewei's S-adic Subspace Theorem used below:
    the rational places infinity, 2, and 3; epsilon = 1/10; positive integer
    vectors; coordinate forms except for the first 2-adic form, which is
    B + c·w. These forms have determinant 1. H bounds the maximum coordinate.
    The displayed inequality is the tenth power of the usual product bound.
    Proper rational subspaces may be enlarged to rational hyperplanes.
    This is a proposition passed as a hypothesis, never a new axiom. -/
def SchlickeweiTwoThree : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (c : Fin k → ℚ),
    ∃ A : Finset (ℚ × (Fin k → ℚ)), ∀ (B H : ℕ) (w : Fin k → ℕ),
      0 < B → B ≤ H → (∀ i, 0 < w i ∧ w i ≤ H) →
      (((B:ℚ)*padicNorm 3 B*padicNorm 2 ((B:ℚ)+∑ i,c i*w i) *
        ∏ i, ((w i:ℚ)*padicNorm 2 (w i)*padicNorm 3 (w i)))^10 * H ≤ 1) →
      ∃ l ∈ A, l ≠ 0 ∧ l.1*(B:ℚ)+(∑ i,l.2 i*w i)=0

abbrev RationalCoordinates (k : ℕ) := ℚ × (Fin k → ℚ)

private def placeProduct {k : ℕ} (v : ℚ → ℚ) (x : RationalCoordinates k) : ℚ :=
  v x.1 * ∏ i, v (x.2 i)

/-- Rational S-adic Subspace Theorem, in the product-of-forms version of
    Theorem 5 of Varjú, arXiv:2104.04367. The usual archimedean place is
    present, together with an arbitrary finite set of primes. A rational
    linear automorphism specifies an arbitrary independent coordinate system
    of linear forms. The dimension is k+1 ≥ 2. Writing epsilon = 1/m and
    raising to power m gives the height inequality entirely over ℚ.
    The height H may be any integer upper bound on the maximum absolute
    coordinate; taking the maximum itself recovers the usual formulation. -/
def RationalSAdicSubspaceTheorem : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ k : ℕ, 0 < k → ∀ m : ℕ, 0 < m →
  ∀ (arch : RationalCoordinates k ≃ₗ[ℚ] RationalCoordinates k)
    (localForms : ℕ → RationalCoordinates k ≃ₗ[ℚ] RationalCoordinates k),
  ∃ A : Finset (RationalCoordinates k), ∀ (b : ℤ) (w : Fin k → ℤ) (H : ℕ),
    (b ≠ 0 ∨ ∃ i, w i ≠ 0) → b.natAbs ≤ H → (∀ i, (w i).natAbs ≤ H) →
    let x : RationalCoordinates k := (b, fun i => (w i:ℚ))
    (placeProduct abs (arch x) * ∏ p ∈ P,placeProduct (padicNorm p) (localForms p x))^m * H ≤ 1 →
    ∃ l ∈ A, l ≠ 0 ∧ l.1*(b:ℚ)+(∑ i,l.2 i*w i)=0

private def twoForms {k : ℕ} (c : Fin k → ℚ) :
    RationalCoordinates k ≃ₗ[ℚ] RationalCoordinates k where
  toFun x := (x.1+∑ i,c i*x.2 i,x.2)
  invFun x := (x.1-∑ i,c i*x.2 i,x.2)
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · simp [mul_add,Finset.sum_add_distrib]; ring
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · change a*x.1 + (∑ i,c i*(a*x.2 i))=a*(x.1+(∑ i,c i*x.2 i))
      rw [mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rfl

theorem schlickewei_specialization (h : RationalSAdicSubspaceTheorem) :
    SchlickeweiTwoThree := by
  classical
  intro k hk c
  let idL := LinearEquiv.refl ℚ (RationalCoordinates k)
  let locals : ℕ → RationalCoordinates k ≃ₗ[ℚ] RationalCoordinates k :=
    fun p => if p=2 then twoForms c else idL
  have primes : ∀ p ∈ ({2,3}:Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  obtain ⟨A,hA⟩ := h {2,3} primes k hk 10 (by decide) idL locals
  refine ⟨A,?_⟩
  intro B H w hB hBH hw small
  have h' := hA (B:ℤ) (fun i => (w i:ℤ)) H
    (Or.inl (by exact_mod_cast hB.ne')) hBH (fun i => (hw i).2)
  apply h'
  simp [placeProduct,locals,idL,twoForms,Nat.abs_cast,Finset.prod_mul_distrib] at small ⊢
  convert small using 1
  ring

private def often (p : ℕ → Prop) : Prop := ∀ N, ∃ n ≥ N, p n

private theorem often_mono {p q : ℕ → Prop} (h : often p) (imp : ∀ n, p n → q n) :
    often q := by
  intro N
  obtain ⟨n,hn,hp⟩ := h N
  exact ⟨n,hn,imp n hp⟩

private theorem often_or {p q : ℕ → Prop} (h : often fun n => p n ∨ q n) :
    often p ∨ often q := by
  by_cases fp : often p
  · exact Or.inl fp
  right
  unfold often at fp
  push_neg at fp
  obtain ⟨N,hp⟩ := fp
  intro M
  obtain ⟨n,hn,ho⟩ := h (max N M)
  exact ⟨n,le_trans (le_max_right _ _) hn,ho.resolve_left (hp n (le_trans (le_max_left _ _) hn))⟩

private theorem often_finite {α : Type*} [DecidableEq α] (s : Finset α) (p : α → ℕ → Prop)
    (h : often fun n => ∃ a ∈ s, p a n) : ∃ a ∈ s, often (p a) := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨_,_,he⟩ := h 0; simp at he
  | @insert a s ha ih =>
    have ho := often_or (p:=p a) (q:=fun n => ∃ t ∈ s,p t n)
      (often_mono h (by intro n; simp only [Finset.mem_insert,exists_eq_or_imp]; tauto))
    rcases ho with h | h
    · exact ⟨a,Finset.mem_insert_self _ _,h⟩
    · obtain ⟨t,ht,f⟩ := ih h; exact ⟨t,Finset.mem_insert_of_mem ht,f⟩

private def first (n : ℕ) := 3^n*scaled n
private def whole (n : ℕ) := scaled (2*n)
private def bound (n : ℕ) := 8*9^n
private def wt (n i : ℕ) := 2^i*3^(2*n-1-i)

private theorem norm_pow (p : ℕ) [Fact p.Prime] (a : ℚ) (n : ℕ) :
    padicNorm p (a^n)=(padicNorm p a)^n := by
  induction n with
  | zero => simp [padicNorm.one]
  | succ n ih => rw [pow_succ,padicNorm.mul,ih,pow_succ]

private theorem norm_two_three : padicNorm 2 3=1 := by
  exact padicNorm.padicNorm_of_prime_of_ne (p:=2) (q:=3) (by decide)
private theorem norm_three_two : padicNorm 3 2=1 := by
  exact padicNorm.padicNorm_of_prime_of_ne (p:=3) (q:=2) (by decide)
private theorem norm_two_two : padicNorm 2 2=(2:ℚ)⁻¹  := padicNorm.padicNorm_p (p:=2) (by decide)
private theorem norm_three_three : padicNorm 3 3=(3:ℚ)⁻¹  := padicNorm.padicNorm_p (p:=3) (by decide)

private theorem norm_nat_le (p a : ℕ) [Fact p.Prime] : padicNorm p a ≤ 1 := by
  exact_mod_cast (padicNorm.of_int (p:=p) (a:ℤ))

private theorem wt_unit (n i : ℕ) :
    ((wt n i:ℕ):ℚ)*padicNorm 2 (wt n i)*padicNorm 3 (wt n i)=1 := by
  unfold wt
  push_cast
  simp only [padicNorm.mul,norm_pow,norm_two_three,norm_three_two,norm_two_two,
    norm_three_three,one_pow,mul_one,one_mul,inv_pow]
  field_simp

private theorem first_three (n : ℕ) : padicNorm 3 (first n) ≤ (3:ℚ)⁻¹^n := by
  unfold first
  push_cast
  rw [padicNorm.mul,norm_pow,norm_three_three]
  exact mul_le_of_le_one_right (by positivity) (norm_nat_le _ _)

private theorem whole_two (n : ℕ) : padicNorm 2 (whole n) ≤ (4:ℚ)⁻¹^n := by
  unfold whole scaled
  push_cast
  rw [padicNorm.mul,norm_pow,norm_two_two,pow_mul]
  norm_num
  exact norm_nat_le _ _

private theorem first_pos (n : ℕ) : 0 < first n := lt_of_lt_of_le (by positivity) (window_first_coordinate n).1
private theorem first_bound (n : ℕ) : first n ≤ bound n := (window_first_coordinate n).2.1

private theorem product_estimate (n : ℕ) :
    (first n:ℚ)*padicNorm 3 (first n)*padicNorm 2 (whole n) ≤ 8*((3:ℚ)/4)^n := by
  have A : (first n:ℚ) ≤ 8*9^n := by exact_mod_cast first_bound n
  have U := mul_le_mul A (first_three n) (padicNorm.nonneg _) (by positivity)
  have V := mul_le_mul U (whole_two n) (padicNorm.nonneg _) (by positivity)
  convert V using 1
  rw [show (9:ℚ) = 3*3 by norm_num, mul_pow]
  rw [div_pow]
  field_simp
  ring

private theorem estimate_tenth {n : ℕ} (hn : 100 ≤ n) :
    (8*((3:ℚ)/4)^n)^10*(bound n:ℚ) ≤ 1 := by
  have small : (9*((3:ℚ)/4)^10)^n ≤ (9*((3:ℚ)/4)^10)^100 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  calc _ = 8^11*(9*((3:ℚ)/4)^10)^n := by
        unfold bound
        push_cast
        rw [mul_pow,mul_pow,←pow_mul, Nat.mul_comm n 10,pow_mul]
        ring
       _ ≤ 8^11*(9*((3:ℚ)/4)^10)^100 := mul_le_mul_of_nonneg_left small (by positivity)
       _ ≤ _ := by norm_num

private def admissible (n u : ℕ) : Prop :=
  0<u ∧ u ≤ bound n ∧ n*u ≤ first n ∧ (u:ℚ)*padicNorm 2 u*padicNorm 3 u=1

private theorem n_two_pow (n : ℕ) : (n+2)*2^n ≤ 2*3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 2^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
    simp only [pow_succ]
    nlinarith only [ih,h]

private theorem actual_admissible {n i : ℕ} (lo : n ≤ i) (hi : i<2*n) :
    admissible n (wt n i) := by
  have h := weight_upper lo hi
  change wt n i ≤ 2^n*3^n at h
  have eq : 9^n=3^n*3^n := by rw [←mul_pow]; norm_num
  have h2 : 2^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
  refine ⟨by unfold wt; positivity,?_,?_,wt_unit _ _⟩
  · unfold bound; rw [eq]
    exact le_trans h (by nlinarith only [Nat.mul_le_mul_right (3^n) h2])
  · calc n*wt n i ≤ n*(2^n*3^n) := Nat.mul_le_mul_left _ h
         _ ≤ ((n+2)*2^n)*3^n := by ring_nf; omega
         _ ≤ (2*3^n)*3^n := Nat.mul_le_mul_right _ (n_two_pow n)
         _ ≤ 7*9^n := by rw [eq]; nlinarith only [Nat.zero_le (3^n*3^n)]
         _ ≤ first n := (window_first_coordinate n).1

private theorem dominant {k : ℕ} {s : ℕ → Prop} (hs : often s)
    (w : ℕ → Fin k → ℕ) (good : ∀ n, s n → ∀ i, admissible n (w n i))
    {a : ℚ} (d : Fin k → ℚ) (rel : ∀ n, s n →
    a*(first n:ℚ)+∑ i,d i*w n i=0) : a=0 := by
  by_contra ha
  have pos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨N,hN⟩ := exists_nat_gt ((∑ i,|d i|)/|a|)
  obtain ⟨n,hn,hmem⟩ := hs N
  have X := rel n hmem
  have heq : a*(first n:ℚ) = -(∑ i,d i*w n i) := by linarith only [X]
  have bpos : (0:ℚ)<first n := by exact_mod_cast first_pos n
  have tri : |a| * (first n:ℚ) ≤ ∑ i,|d i| * (w n i:ℚ) := by
    rw [← abs_of_pos bpos,← abs_mul,heq,abs_neg]
    simpa only [abs_mul,Nat.abs_cast] using Finset.abs_sum_le_sum_abs (fun i => d i*(w n i:ℚ)) Finset.univ
  have up : (n:ℚ)*(∑ i,|d i| * (w n i:ℚ)) ≤ (∑ i,|d i|)*(first n:ℚ) := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have wi : (n:ℚ)*w n i ≤ first n := by exact_mod_cast (good n hmem i).2.2.1
    calc (n:ℚ)*(|d i| * w n i) = |d i| * ((n:ℚ)*w n i) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left wi (abs_nonneg _)
  have low := mul_le_mul_of_nonneg_left tri (Nat.cast_nonneg n)
  have hlarge : ∑ i,|d i| < (n:ℚ)*|a| := (div_lt_iff₀ pos).mp (hN.trans_le (by exact_mod_cast hn))
  have hstrict := mul_lt_mul_of_pos_right hlarge bpos
  nlinarith only [low,up,hstrict]

/-- Remove one coordinate using a rational linear dependence without
    changing the distinguished 2-adic form. -/
private theorem remove_term {k : ℕ} (p : Fin (k+1)) (c d w : Fin (k+1) → ℚ)
    (hp : d p ≠ 0) (rel : ∑ i,d i*w i=0) :
    ∑ i : Fin k, (c (p.succAbove i)-(c p/d p)*d (p.succAbove i))*w (p.succAbove i) =
      ∑ i,c i*w i := by
  rw [Fin.sum_univ_succAbove _ p] at rel ⊢
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
  have hz : (∑ i : Fin k, d (p.succAbove i)*w (p.succAbove i)) = -(d p*w p) := by linarith
  rw [hz]
  field_simp
  ring

private theorem zero_impossible {n : ℕ} (hn : 8 ≤ n) (h : first n=whole n) : False := by
  have dv : 4^n ∣ first n := by rw [h]; unfold whole scaled; rw [pow_mul]; exact dvd_mul_right _ _
  have co : Nat.Coprime (4^n) (3^n) := ((by decide : Nat.Coprime 4 3).pow_left _).pow_right _
  have dv' : 4^n ∣ scaled n := co.dvd_of_dvd_mul_left dv
  have pos : 0 < scaled n := lt_of_lt_of_le (by positivity) (scaled_bounds n).1
  have small : 8*3^n < 4^n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,pow_add]
    have tr : 3^d ≤ 4^d := Nat.pow_le_pow_left (by decide) _
    have tp : 0 < 4^d := by positivity
    norm_num
    omega
  have other : scaled n ≤ 8*3^n := le_trans (Nat.le_add_right _ _) (scaled_bounds n).2
  have bound := Nat.le_of_dvd pos dv'
  omega

private theorem no_family (theoremInput : SchlickeweiTwoThree) (k : ℕ) :
    ∀ (s : ℕ → Prop) (w : ℕ → Fin k → ℕ) (c : Fin k → ℚ),
    often s → (∀ n, s n → ∀ i, admissible n (w n i)) →
    (∀ n, s n → (first n:ℚ) + ∑ i,c i*w n i = whole n) → False := by
  classical
  induction k with
  | zero =>
    intro s w c hs _ form
    obtain ⟨n,hn,hp⟩ := hs 8
    have eq := form n hp
    simp at eq
    exact zero_impossible hn eq
  | succ k ih =>
    intro s w c hs good form
    obtain ⟨A,hA⟩ := theoremInput (k+1) (by omega) c
    let P (l : ℚ × (Fin (k+1) → ℚ)) (n : ℕ) : Prop :=
      s n ∧ l ≠ 0 ∧ l.1*(first n:ℚ)+(∑ i,l.2 i*w n i)=0
    have hits : often (fun n => ∃ l ∈ A, P l n) := by
      intro N
      obtain ⟨n,hn,hp⟩ := hs (max 100 N)
      have h100 : 100 ≤ n := le_trans (le_max_left _ _) hn
      have loc := hA (first n) (bound n) (w n) (first_pos n) (first_bound n)
        (fun i => ⟨(good n hp i).1,(good n hp i).2.1⟩)
      have unit : (∏ i, ((w n i:ℚ)*padicNorm 2 (w n i)*padicNorm 3 (w n i)))=1 :=
        Finset.prod_eq_one (fun i _ => (good n hp i).2.2.2)
      have estimate := product_estimate n
      have pn : 0 ≤ (first n:ℚ)*padicNorm 3 (first n)*padicNorm 2 (whole n) := by
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (padicNorm.nonneg _)) (padicNorm.nonneg _)
      have powbound := pow_le_pow_left₀ pn estimate 10
      rw [unit,mul_one,form n hp] at loc
      obtain ⟨l,hl,hnz,hrel⟩ := loc ((mul_le_mul_of_nonneg_right powbound (Nat.cast_nonneg _)).trans (estimate_tenth h100))
      exact ⟨n,le_trans (le_max_right _ _) hn,l,hl,hp,hnz,hrel⟩
    obtain ⟨l,_,hf⟩ := often_finite A P hits
    have zero : l.1=0 := dominant hf w (fun n h => good n h.1) l.2 (fun _ h => h.2.2)
    obtain ⟨n,_,hn⟩ := hf 0
    have someCoeff : ∃ p,l.2 p ≠ 0 := by
      by_contra! all
      apply hn.2.1
      exact Prod.ext zero (funext all)
    obtain ⟨p,hp⟩ := someCoeff
    apply ih (P l) (fun n i => w n (p.succAbove i))
      (fun i => c (p.succAbove i)-(c p/l.2 p)*l.2 (p.succAbove i)) hf
      (fun n h i => good n h.1 _)
    intro n h
    have relation : ∑ i,l.2 i*(w n i:ℚ)=0 := by simpa [zero] using h.2.2
    rw [remove_term p c l.2 (fun i => (w n i:ℚ)) hp relation]
    exact form n h.1

private def spots (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => height (n+i) 8 % 2 = 0)

private def enumerated (k n : ℕ) (j : Fin k) : ℕ :=
  if h : (spots n).card=k then wt n (n+((spots n).orderIsoOfFin h j).val) else 1

private theorem enumerate_good {n k : ℕ} (card : (spots n).card=k) (j : Fin k) :
    admissible n (enumerated k n j) := by
  rw [enumerated,dif_pos card]
  let t := (spots n).orderIsoOfFin card j
  have h := (Finset.mem_filter.mp t.property).1
  have lt := Finset.mem_range.mp h
  apply actual_admissible (by omega)
  change n+t.val < 2*n
  omega

private theorem enumerate_sum {n k : ℕ} (card : (spots n).card=k) :
    ∑ i : Fin k, enumerated k n i = weightSum n n := by
  let e := ((spots n).orderIsoOfFin card).toEquiv
  have he : ∑ i : Fin k, enumerated k n i = ∑ t : (spots n), wt n (n+t.val) := by
    simpa [enumerated,card,e] using e.sum_comp (fun t : (spots n) => wt n (n+t.val))
  rw [he]
  change (∑ i ∈ (spots n).attach, wt n (n+i.val))=_
  rw [Finset.sum_attach (spots n) (fun i => wt n (n+i))]
  unfold spots weightSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [show n-1-i=2*n-1-(n+i) by omega]
  by_cases p : height (n+i) 8 % 2=0 <;> simp [p,wt,digit]

private theorem fixed_count_finite (input : SchlickeweiTwoThree) (k : ℕ) :
    ¬often (fun n => (spots n).card=k) := by
  intro hf
  apply no_family input k (fun n => (spots n).card=k) (enumerated k) (fun _ => 1) hf
    (fun _ hn i => enumerate_good hn i)
  intro n hn
  have h := scaled_window n n
  rw [show n+n=2*n by omega,←enumerate_sum hn] at h
  simp only [one_mul,←Nat.cast_sum]
  exact_mod_cast h.symm

/-- Conditional precisely on the published rational S-adic Subspace Theorem
    instance, every sufficiently late dyadic window has arbitrarily many
    even heights in the original seed-8 trajectory. -/
theorem unbounded_windows_of_schlickewei (input : SchlickeweiTwoThree) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, evens n + M ≤ evens (2*n) := by
  classical
  intro M
  by_contra! h
  have visits : often fun n => ∃ a ∈ Finset.range M, (spots n).card=a := by
    intro N
    obtain ⟨n,hn,bad⟩ := h N
    have hc := evens_window_card n n
    change evens (n+n)=evens n+(spots n).card at hc
    rw [show n+n=2*n by omega] at hc
    exact ⟨n,hn,_,Finset.mem_range.mpr (by omega),rfl⟩
  obtain ⟨k,_,hk⟩ := often_finite (Finset.range M) (fun a n => (spots n).card=a) visits
  exact fixed_count_finite input k hk

/-- Every fixed multiple of floor(log₂ n) is eventually a lower bound for
    the actual number of even heights, under the explicit classical input. -/
theorem superlogarithmic_of_schlickewei (input : SchlickeweiTwoThree) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M*Nat.log 2 n ≤ evens n :=
  superlog_of_windows (unbounded_windows_of_schlickewei input)

/-- The published theorem for general independent rational linear forms
    suffices for the superlogarithmic lower bound on the seed-8 orbit. -/
theorem superlogarithmic_of_subspace_theorem (input : RationalSAdicSubspaceTheorem) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M*Nat.log 2 n ≤ evens n :=
  superlogarithmic_of_schlickewei (schlickewei_specialization input)

/-- The same conclusion in its usual real asymptotic notation. -/
theorem superlog_limit_of_subspace_theorem (input : RationalSAdicSubspaceTheorem) :
    Tendsto (fun n : ℕ => (evens n:ℝ) / Real.log n) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨M,hM⟩ := exists_nat_gt b
  obtain ⟨N,hN⟩ := superlogarithmic_of_subspace_theorem input (2*M)
  filter_upwards [eventually_ge_atTop (max 2 N)] with n hn
  have h2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hNn : N ≤ n := le_trans (le_max_right _ _) hn
  have logpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have lelog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using h2)
  have lepow : (n:ℝ) ≤ (2:ℝ)^((Nat.log 2 n)+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have logbound := Real.log_le_log (by exact_mod_cast (by omega : 0<n)) lepow
  rw [Real.log_pow] at logbound
  push_cast at logbound
  have smallLog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have tnonneg : 0 ≤ (Nat.log 2 n:ℝ)+1 := by positivity
  have upper := mul_le_mul_of_nonneg_left smallLog tnonneg
  have tpos : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast lelog
  have logtwo : Real.log (n:ℝ) ≤ 2*(Nat.log 2 n:ℝ) := by linarith
  apply (le_div_iff₀ logpos).mpr
  calc b*Real.log n ≤ (M:ℝ)*Real.log n := mul_le_mul_of_nonneg_right hM.le logpos.le
       _ ≤ M*(2*(Nat.log 2 n:ℝ)) := mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg _)
       _ = (2*(M:ℝ))*(Nat.log 2 n:ℝ) := by ring
       _ ≤ evens n := by exact_mod_cast hN n hNn

#print axioms superlog_limit_of_subspace_theorem
#print axioms schlickewei_specialization
#print axioms superlogarithmic_of_subspace_theorem
#print axioms unbounded_windows_of_schlickewei
#print axioms superlogarithmic_of_schlickewei
end Antihydra.OrbitWindow
