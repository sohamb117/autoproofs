import proofs.Antihydra.OrbitWindow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

namespace Antihydra.QuantitativeWindows

open OrbitWindow

/-- The positive coordinate attached to a single even time in [n,2n). -/
def weight (n t : ℕ) := 2^t * 3^(2*n-1-t)

/-- Shifting an index by d multiplies its coordinate by (2/3)^d. -/
theorem weight_shift {n a d : ℕ} (ht : a+d < 2*n) :
    3^d * weight n (a+d) = 2^d * weight n a := by
  have h : 2*n-1-a = d+(2*n-1-(a+d)) := by omega
  unfold weight
  rw [h,pow_add 3,pow_add 2]
  ring

/-- The ratio between the first coordinate and a pure coordinate determines
    the absolute time to within a factor 8/7, uniformly in the window. -/
theorem first_weight_ratio {n t : ℕ} (ht : t < 2*n) :
    21*3^t*weight n t ≤ (3^n*scaled n)*2^t ∧
    (3^n*scaled n)*2^t ≤ 24*3^t*weight n t := by
  have h : 2*n = t+(2*n-1-t)+1 := by omega
  have hpow : 9^n = 3^t*3^(2*n-1-t)*3 := by
    calc (9:ℕ)^n = 3^(2*n) := by rw [pow_mul]; norm_num
         _ = 3^(t+(2*n-1-t)+1) := congrArg ((3:ℕ)^·) h
         _ = _ := by rw [pow_succ, pow_add 3 t]
  obtain ⟨lo,hi,_⟩ := window_first_coordinate n
  rw [hpow] at lo hi
  have l := Nat.mul_le_mul_right (2^t) lo
  have u := Nat.mul_le_mul_right (2^t) hi
  unfold weight
  constructor <;> nlinarith only [l,u]

/-- A weakly increasing profile is determined by the range of the strictly
    increasing map i ↦ i + f(i). This bounds the number of discretized forms. -/
theorem monotone_profiles (r B : ℕ) :
    Nat.card {f : Fin r → Fin (B+1) // Monotone f} ≤ 2^(B+r+1) := by
  classical
  let incr (f : Fin r → Fin (B+1)) (i : Fin r) : Fin (B+r+1) :=
    ⟨(f i).val+i.val,by have := (f i).isLt; have := i.isLt; omega⟩
  have increasing {f : Fin r → Fin (B+1)} (h : Monotone f) : StrictMono (incr f) := by
    intro i j hij
    have hle : (f i).val ≤ (f j).val := h hij.le
    have hlt : i.val < j.val := hij
    change (f i).val+i.val < (f j).val+j.val
    omega
  let code (f : {f : Fin r → Fin (B+1) // Monotone f}) := Set.range (incr f.val)
  have inj : Function.Injective code := by
    intro f g he
    have eq := ((increasing f.property).range_inj (increasing g.property)).mp he
    apply Subtype.ext
    funext i
    have h := congrArg Fin.val (congrFun eq i)
    exact Fin.ext (Nat.add_right_cancel h)
  have h := Nat.card_le_card_of_injective code inj
  simpa [Nat.card_eq_fintype_card] using h

/-- Strict positivity excludes all exceptional spaces defined by at least
    one vanishing nonempty subset sum of coordinates. -/
theorem positive_subsum {d : ℕ} (x : Fin d → ℕ) (hx : ∀ i, 0 < x i)
    (s : Finset (Fin d)) (hs : s.Nonempty) : 0 < ∑ i ∈ s, x i :=
  Finset.sum_pos (fun i _ => hx i) hs

private theorem evens_mono : Monotone evens := by
  apply monotone_nat_of_le_succ
  intro n
  rw [evens]
  omega

/-- Number of even heights in a true seed-8 dyadic window. -/
def windowCount (j : ℕ) := evens (2^(j+1)) - evens (2^j)

def sparse (K L : ℕ) := (Finset.range L).filter fun j => windowCount j ≤ K

/-- Conservative numerical budget used in the quantitative paper. -/
def budget (K : ℕ) := 2^(10000*(K+2))

private theorem telescope (L : ℕ) :
    (∑ j ∈ Finset.range L, windowCount j) + evens 1 = evens (2^L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h : evens (2^L) ≤ evens (2^(L+1)) :=
      evens_mono (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Finset.sum_range_succ]
    unfold windowCount at *
    omega

/-- The written Diophantine argument proves its sparse-window input.
    This elementary implication does not assume a density theorem. -/
theorem count_from_sparse (K L : ℕ) :
    (K+1)*(L-(sparse K L).card) ≤ evens (2^L) := by
  let good := (Finset.range L).filter fun j => ¬ windowCount j ≤ K
  have total : good.card+(sparse K L).card = L := by
    simpa [good,sparse, Nat.add_comm] using
      (Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.range L)
        (p := fun j => windowCount j ≤ K))
  have part : good.card*(K+1) ≤ ∑ j ∈ good, windowCount j := by
    calc good.card*(K+1) = ∑ _j ∈ good, (K+1) := by simp
         _ ≤ _ := by
           apply Finset.sum_le_sum
           intro j hj
           have h := (Finset.mem_filter.mp hj).2
           omega
  have sum_le : (∑ j ∈ good, windowCount j) ≤
      (∑ j ∈ Finset.range L, windowCount j) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hgood : L-(sparse K L).card = good.card := by omega
  rw [hgood,Nat.mul_comm]
  exact part.trans (sum_le.trans (by have := telescope L; omega))

/-- The externally proved budget gives a uniform, explicit threshold in K
    for the seed's all-prefix count. No axiom asserts the budget. -/
theorem seed_bound_from_budget
    (cover : ∀ K L, (sparse K L).card ≤ budget K)
    {K N : ℕ} (threshold : 2*budget K ≤ Nat.log 2 N) (hN : 1 ≤ N) :
    (K+1)*Nat.log 2 N ≤ 2*evens N := by
  let L := Nat.log 2 N
  have h := count_from_sparse K L
  have b := cover K L
  have t : 2*budget K ≤ L := threshold
  have cmp : L ≤ 2*(L-(sparse K L).card) := by omega
  have step := Nat.mul_le_mul_left (K+1) cmp
  have hp := evens_mono (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
  change (K+1)*L ≤ _
  calc
    (K+1)*L ≤ (K+1)*(2*(L-(sparse K L).card)) := step
    _ = 2*((K+1)*(L-(sparse K L).card)) := by ring
    _ ≤ 2*evens (2^L) := Nat.mul_le_mul_left 2 h
    _ ≤ 2*evens N := Nat.mul_le_mul_left 2 hp

/-- An all-prefix iterated-log bound with an explicit lower threshold.
    All logarithms here are floor logarithms to base two. -/
theorem seed_loglog_from_budget
    (cover : ∀ K L, (sparse K L).card ≤ budget K)
    {N : ℕ} (hN : 1 ≤ N) (large : 40002 ≤ Nat.log 2 (Nat.log 2 N)) :
    Nat.log 2 (Nat.log 2 N) * Nat.log 2 N ≤ 40000*evens N := by
  let L := Nat.log 2 N
  let v := Nat.log 2 L
  let K := v/20000
  have hv : 40002 ≤ v := large
  have hL : L ≠ 0 := by intro hz; simp [v,hz] at hv
  have he : 10000*(K+2)+1 ≤ v := by dsimp [K]; omega
  have hb : 2*budget K ≤ L := by
    calc 2*budget K = 2^(10000*(K+2)+1) := by rw [pow_succ]; simp [budget,Nat.mul_comm]
         _ ≤ 2^v := Nat.pow_le_pow_right (by decide) he
         _ ≤ L := Nat.pow_log_le_self 2 hL
  have bound := seed_bound_from_budget cover hb hN
  have hk : v ≤ 20000*(K+1) := by dsimp [K]; omega
  change v*L ≤ _
  calc
    v*L ≤ (20000*(K+1))*L := Nat.mul_le_mul_right L hk
    _ = 20000*((K+1)*L) := by ring
    _ ≤ 20000*(2*evens N) := Nat.mul_le_mul_left 20000 bound
    _ = 40000*evens N := by ring

#print axioms weight_shift
#print axioms first_weight_ratio
#print axioms monotone_profiles
#print axioms positive_subsum
#print axioms count_from_sparse
#print axioms seed_bound_from_budget
#print axioms seed_loglog_from_budget

end Antihydra.QuantitativeWindows
