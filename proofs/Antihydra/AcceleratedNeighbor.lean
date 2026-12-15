import proofs.Antihydra.AcceleratedDouble
import proofs.Antihydra.AcceleratedFoldEntropy

namespace Antihydra.AcceleratedNeighbor

open Finset AcceleratedFold AcceleratedFoldReduce AcceleratedFoldDigits

abbrev Word (n : ℕ) := Fin n → Fin 2

def bit {n : ℕ} (w : Word n) (i : ℕ) : ℕ := if h : i<n then (w ⟨i,h⟩).val else 0

def weight {n : ℕ} (w : Word n) := ∑ i, (w i).val

def short {d : ℕ} (w : Word (2*d+2)) (j : Fin d) := bit w j+bit w (d+j)
def long {d : ℕ} (w : Word (2*d+2)) (j : Fin (d+1)) := bit w j+bit w (d+1+j)
def code {d : ℕ} (w : Word (2*d+2)) :=
  (value (short w)%modulus d, value (long w)%modulus (d+1))

private theorem bit_le {n : ℕ} (w : Word n) (i : ℕ) : bit w i≤1 := by
  unfold bit
  split
  next h => have := (w ⟨i,h⟩).isLt; omega
  next => decide

private theorem weight_range {n : ℕ} (w : Word n) : ∑ i ∈ range n, bit w i=weight w := by
  rw [←Fin.sum_univ_eq_sum_range (bit w) n]
  simp [weight,bit]

theorem long_total {d : ℕ} (w : Word (2*d+2)) : total (long w)=weight w := by
  simp only [total,long,sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (bit w) _,Fin.sum_univ_eq_sum_range (fun i => bit w (d+1+i)) _,
    ←sum_range_add,show d+1+(d+1)=2*d+2 by omega,weight_range]

theorem short_total {d : ℕ} (w : Word (2*d+2)) : total (short w) ≤ weight w := by
  simp only [total,short,sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (bit w) _,Fin.sum_univ_eq_sum_range (fun i => bit w (d+i)) _,
    ←sum_range_add,←weight_range]
  exact sum_le_sum_of_subset (range_mono (by omega))

private theorem normalized_small {d : ℕ} (f : Fin d→ℕ) (stable : ∀i, f i≤2) (small : total f<d) :
    Normalized f := by
  refine ⟨stable,?_⟩
  by_contra! all
  have pos (i : Fin d) : 1≤f i := Nat.pos_of_ne_zero (all i)
  have sum := sum_le_sum (s:=univ) (fun i _ => pos i)
  have bound : d≤total f := by simpa [total] using sum
  omega

theorem profiles_determine {d : ℕ} {w v : Word (2*d+2)}
    (hs : short w=short v) (hl : long w=long v) (zero : ∃ i, short w i=0) : w=v := by
  have sh (i : ℕ) (hi : i<d) : bit w i+bit w (d+i)=bit v i+bit v (d+i) := congrFun hs ⟨i,hi⟩
  have lg (i : ℕ) (hi : i≤d) : bit w i+bit w (d+1+i)=bit v i+bit v (d+1+i) :=
    congrFun hl ⟨i,by omega⟩
  have equalDiff (i : ℕ) (hi : i≤d) :
      bit w d+bit v (d+i)=bit v d+bit w (d+i) := by
    induction i with
    | zero => simp [Nat.add_comm]
    | succ i ih =>
      have p := ih (by omega)
      have s := sh i (by omega)
      have l := lg i (by omega)
      rw [show d+1+i=d+(i+1) by omega] at l
      omega
  obtain ⟨j,z⟩ := zero
  change bit w j+bit w (d+j)=0 at z
  have other := sh j j.isLt
  have base : bit w d=bit v d := by have := equalDiff j j.isLt.le; omega
  have second (i : ℕ) (hi : i≤d) : bit w (d+i)=bit v (d+i) := by
    have := equalDiff i hi
    omega
  funext j
  have eq : bit w j.val=bit v j.val := by
    by_cases before : j.val<d
    · have := second j.val before.le
      have := sh j.val before
      omega
    by_cases last : j.val=2*d+1
    · have l := lg d le_rfl
      rw [show d+1+d=2*d+1 by omega] at l
      rw [last]; omega
    · have bound := j.isLt
      let i := j.val-d
      have eq : d+i=j.val := by dsimp [i]; omega
      simpa only [eq] using second i (by dsimp [i]; omega)
  exact Fin.ext (by simpa [bit,j.isLt] using eq)

def sparse (d t : ℕ) := univ.filter (fun w : Word (2*d+2) => weight w≤t)
def possible (d t : ℕ) := (sparse d t).image code

/-- Below half density both normalized profiles have a zero. Adjacent
    folded endpoint residues then identify the entire binary trace. -/
theorem sparse_injective {d t : ℕ} (ht : t<d) : Set.InjOn (code (d:=d)) ↑(sparse d t) := by
  intro w hw v hv eq
  have hd : 0<d := by omega
  have pair (z : Word (2*d+2)) (hz : z∈sparse d t) : Normalized (short z) ∧ Normalized (long z) := by
    have wt := (mem_filter.mp hz).2
    have a := short_total z
    have b := long_total z
    constructor
    · exact normalized_small _ (fun i => by unfold short; have := bit_le z i; have := bit_le z (d+i); omega) (by omega)
    · exact normalized_small _ (fun i => by unfold long; have := bit_le z i; have := bit_le z (d+1+i); omega) (by omega)
  have pw := pair w hw
  have pv := pair v hv
  have s := normalized_unique hd pw.1 pv.1 (show Nat.ModEq (modulus d) _ _ from congrArg Prod.fst eq)
  have l := normalized_unique (by omega) pw.2 pv.2 (show Nat.ModEq (modulus (d+1)) _ _ from congrArg Prod.snd eq)
  exact profiles_determine s l pw.1.2

theorem possible_card {d t : ℕ} (ht : t<d) : (possible d t).card=(sparse d t).card :=
  card_image_of_injOn (sparse_injective ht)

private def mass {n : ℕ} (w : Word n) := ∏ i, (2:ℕ)^(1-(w i).val)

private theorem mass_eq {n : ℕ} (w : Word n) : mass w=2^(n-weight w) := by
  have e : ∑ i, (1-(w i).val) + weight w=n := by
    unfold weight
    rw [←sum_add_distrib]
    have each (i : Fin n) : 1-(w i).val+(w i).val=1 := by have := (w i).isLt; omega
    simp [each]
  have exponent : n-weight w=∑ i, (1-(w i).val) := by omega
  simp only [mass,exponent,Finset.prod_pow_eq_pow_sum]

private theorem total_mass (n : ℕ) : (∑ w : Word n, mass w)=3^n := by
  have one : (∑ a : Fin 2,(2:ℕ)^(1-a.val))=3 := by decide
  unfold mass
  rw [←Fintype.prod_sum (fun (_ : Fin n) (a : Fin 2) => (2:ℕ)^(1-a.val))]
  simp [one]

theorem joint_bound {d t : ℕ} (ht : t<d) :
    (possible d t).card*2^(2*d+2-t) ≤ 3^(2*d+2) := by
  rw [possible_card ht,←total_mass]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=sparse d t) (fun w => Nat.zero_le (mass w)))
  apply (sparse d t).card_nsmul_le_sum mass
  intro w hw
  rw [mass_eq]
  apply Nat.pow_le_pow_right (by decide)
  have := (mem_filter.mp hw).2
  omega

#print axioms sparse_injective
#print axioms joint_bound

end Antihydra.AcceleratedNeighbor
