import proofs.Antihydra.TrueCofactor
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Antihydra.TrueCofactorEqual

/-- The two-logarithm estimate quoted by J. C. Lagarias,
arXiv:math/0512006, proof of (2.4), p. 11, from Simons and de Weger,
Lemma 12. We clear its positive denominators by raising to the tenth power.
The published lower bound is 1/(484 d^(133/10)). -/
def RhinBound : Prop := ∀ k d : ℕ, 0<d →
  1 < (484:ℝ)^10 * (d:ℝ)^133 *
    |(k:ℝ)*Real.log 2-(d:ℝ)*Real.log 3|^10

private theorem reduce {x z d a b u : ℕ} (pos : 0<x)
    (hx : x=2^a*u) (hz : z=2^b*u) (hi : 1<(z:ℝ)/((3/2:ℝ)^d*x)) :
    ∃ k : ℕ, (z:ℝ)/((3/2:ℝ)^d*x)=(2:ℝ)^k/3^d ∧ 3^d<2^k := by
  have up : 0<(u:ℝ) := by
    have un : u≠0 := by
      rintro rfl
      simp at hx
      omega
    exact_mod_cast Nat.pos_of_ne_zero un
  have q : (z:ℝ)/((3/2:ℝ)^d*x)=(2:ℝ)^(d+b)/((3:ℝ)^d*2^a) := by
    rw [hx,hz,pow_add,div_pow]
    push_cast
    field_simp
    ring
  rw [q] at hi
  have h := (lt_div_iff₀ (show (0:ℝ)<3^d*2^a by positivity)).mp hi
  rw [one_mul] at h
  have hn : 3^d*2^a<2^(d+b) := by exact_mod_cast h
  have powle : 2^a≤3^d*2^a := Nat.le_mul_of_pos_left _ (by positivity)
  have idx := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lt_of_le_of_lt powle hn)
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le idx.le
  have shape : (2:ℝ)^(d+b)/(3^d*2^a)=(2:ℝ)^k/3^d := by rw [eq,pow_add];field_simp;ring
  have big := (lt_div_iff₀ (show (0:ℝ)<3^d by positivity)).mp (hi.trans_eq shape)
  have nk : 3^d<2^k := by exact_mod_cast (by simpa using big : (3:ℝ)^d<2^k)
  exact ⟨k,q.trans shape,nk⟩

private theorem elementary {x d k : ℕ} (pos : 0<x) (lt : 3^d<2^k)
    (small : (2:ℝ)^k/3^d-1 < 1/x) : x<3^d := by
  have succ : (3:ℝ)^d+1≤2^k := by exact_mod_cast (show 3^d+1≤2^k by omega)
  have gap : 1/(3:ℝ)^d≤2^k/3^d-1 := by
    apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ (by positivity)).2
    field_simp
    linarith
  have xr : (0:ℝ)<x := by exact_mod_cast pos
  exact_mod_cast (show (x:ℝ)<3^d from (one_div_lt_one_div (by positivity) xr).mp (gap.trans_lt small))

private theorem rhin {x d k : ℕ} (R : RhinBound) (pos : 0<x) (dp : 0<d)
    (lt : 3^d<2^k) (small : (2:ℝ)^k/3^d-1 < 1/x) :
    x^10<484^10*d^133 := by
  let q := (2:ℝ)^k/3^d
  have greater : 1<q := by
    apply (one_lt_div (by positivity)).2
    exact_mod_cast lt
  have logeq : Real.log q=(k:ℝ)*Real.log 2-(d:ℝ)*Real.log 3 := by
    dsimp [q]
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have bounded : |(k:ℝ)*Real.log 2-(d:ℝ)*Real.log 3| < 1/x := by
    rw [←logeq,abs_of_pos (Real.log_pos greater)]
    exact (Real.log_le_sub_one_of_pos (lt_trans zero_lt_one greater)).trans_lt small
  have pw := pow_le_pow_left₀ (abs_nonneg _) bounded.le 10
  have val := (R k d dp).trans_le (mul_le_mul_of_nonneg_left pw (by positivity))
  rw [one_div,inv_pow,←div_eq_mul_inv,lt_div_iff₀ (show (0:ℝ)< (x:ℝ)^10 by positivity),one_mul] at val
  exact_mod_cast val

open TrueCofactor

/-- Equal odd parts at two genuine times separated by an even height
already require d to be large compared with the initial height. -/
theorem elementary_gap {s d a b u : ℕ} (hit : evens s<evens (s+d))
    (first : y s=2^a*u) (second : y (s+d)=2^b*u) : y s<3^d := by
  obtain ⟨pos,small⟩ := near s d hit
  obtain ⟨k,eq,lt⟩ := reduce (positive s) first second (by change 1<quotient s d;linarith)
  change quotient s d=_ at eq
  rw [eq] at small
  exact elementary (positive s) lt small

/-- Two distinct returns with the same odd cofactor repel exponentially in
their starting time, using only the explicitly stated two-logarithm input. -/
theorem equal_gap (R : RhinBound) {s d a b u : ℕ} (hit : evens s<evens (s+d))
    (first : y s=2^a*u) (second : y (s+d)=2^b*u) : (y s)^10<484^10*d^133 := by
  have dp : 0<d := by
    by_contra! non
    have zero : d=0 := by omega
    simp [zero] at hit
  obtain ⟨pos,small⟩ := near s d hit
  obtain ⟨k,eq,lt⟩ := reduce (positive s) first second (by change 1<quotient s d;linarith)
  change quotient s d=_ at eq
  rw [eq] at small
  exact rhin R (positive s) dp lt small

/-- In a dyadic interval through 2^j, no two runs starting past
11+23j share an odd cofactor. Only the logarithmic initial segment
is discarded, and there is no unknown threshold. -/
theorem dyadic_distinct (R : RhinBound) {j s d a b u : ℕ}
    (late : 11+23*j≤s) (ending : s+d≤2^j) (hit : evens s<evens (s+d))
    (first : y s=2^a*u) : y (s+d)≠2^b*u := by
  intro second
  have bound := equal_gap R hit first second
  have low := lower s
  have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) late
  have factor : (484:ℝ)^10*((2:ℝ)^j)^133 ≤ (7*(3/2:ℝ)^(11+23*j))^10 := by
    rw [pow_add,←mul_assoc,mul_pow]
    have init : (484:ℝ)^10≤(7*(3/2:ℝ)^11)^10 := by norm_num
    have compare : ((2:ℝ)^133)^j ≤ (((3/2:ℝ)^23)^10)^j :=
      pow_le_pow_left₀ (by positivity) (by norm_num) j
    have ll : ((2:ℝ)^j)^133=((2:ℝ)^133)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm j 133]
    have rr : ((3/2:ℝ)^(23*j))^10=(((3/2:ℝ)^23)^10)^j := by
      simp only [←pow_mul];congr 1;ring
    rw [ll,rr]
    exact mul_le_mul init compare (by positivity) (by positivity)
  have ranged : 484^10*d^133 ≤ 484^10*(2^j)^133 := by
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) _
  have positive : (7*(3/2:ℝ)^(11+23*j))^10≤(y s:ℝ)^10 :=
    pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left p (by norm_num)).trans low) _
  have result : (484:ℕ)^10*(2^j)^133≤(y s)^10 := by exact_mod_cast factor.trans positive
  omega

#print axioms elementary_gap
#print axioms equal_gap
#print axioms dyadic_distinct

end Antihydra.TrueCofactorEqual
