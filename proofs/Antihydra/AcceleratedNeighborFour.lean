import proofs.Antihydra.AcceleratedNeighborDescent

namespace Antihydra.AcceleratedNeighborFour

open Finset AcceleratedNeighbor AcceleratedNeighborOrbit AcceleratedNeighborDescent AcceleratedDouble

private theorem bit_le {n : ℕ} (w : Word n) (i : ℕ) : bit w i≤1 := by
  unfold bit
  split
  next h => have := (w ⟨i,h⟩).isLt; omega
  next => decide

private theorem drop_mul (a b K : ℕ) : Nat.ModEq K (a+K*b) a := by
  simpa using (show Nat.ModEq K (K*b) 0 from (dvd_mul_right K b).modEq_zero_nat).add_left a

theorem bits_from_chunk {n : ℕ} (w v : Word n) (s L : ℕ)
    (eq : Nat.ModEq (2^L) (chunk w s L) (chunk v s L)) :
    ∀ i<L, bit w (s+i)=bit v (s+i) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [chunk_succ,chunk_succ,pow_succ] at eq
    have low := eq.of_dvd (dvd_mul_right (2^L) 2)
    have triple := (drop_mul _ _ _).symm.trans (low.trans (drop_mul _ _ _))
    have cop := (by decide : Nat.Coprime 2 3).pow_left L
    have equal := ih (triple.cancel_left_of_coprime cop.gcd_eq_one)
    have identical : chunk w s L=chunk v s L := by
      unfold chunk
      apply sum_congr rfl
      intro i hi
      rw [equal i (mem_range.mp hi)]
    rw [identical] at eq
    have last := (eq.add_left_cancel' _).mul_left_cancel' (by positivity : 2^L≠0)
    intro i hi
    by_cases before : i<L
    · exact equal i before
    rw [show i=L by omega]
    exact last.eq_of_lt_of_lt (by have := bit_le w (s+L); omega) (by have := bit_le v (s+L); omega)

theorem first_bits {n : ℕ} (w v : Word n) (s k l : ℕ)
    (eq : Nat.ModEq (2^k) (chunk w s (k+l)) (chunk v s (k+l))) :
    ∀ i<k, bit w (s+i)=bit v (s+i) := by
  rw [chunk_split,chunk_split] at eq
  have scaled := (drop_mul _ _ _).symm.trans (eq.trans (drop_mul _ _ _))
  have cop := ((by decide : Nat.Coprime 2 3).pow_left k).pow_right l
  exact bits_from_chunk w v s k (scaled.cancel_left_of_coprime cop.gcd_eq_one)

structure Candidate {d : ℕ} (w : Word (2*d+2)) (z : ℕ) : Prop where
  first : bit w 0=1
  early : 7≤4*z/9
  pair : code w=AcceleratedNeighborDescent.residuePair d 7 z
  lower : 11*3^(2*d+1)≤2^(2*d+1)*z
  upper : 2^(2*d+1)*z+2^(2*d+1)≤12*3^(2*d+1)

theorem lift_candidate {d z : ℕ} (hd : 7≤d) {w : Word (2*d+2)} (h : Candidate w z) :
    discrepancy w 7 z (2*d+2)=(AcceleratedFold.modulus (d+1):ℤ)*2^d*defect w z ∧
      (defect w z= -3 ∨ defect w z=0 ∨ defect w z=3 ∨ defect w z=6) :=
  four_defects hd w h.first h.early h.pair h.lower h.upper

/-- At most one full trace and terminal height can occur for each of the
    four candidate defects, independent of the length of the interval. -/
theorem same_defect {d z Z : ℕ} (hd : 7≤d) {w v : Word (2*d+2)}
    (hw : Candidate w z) (hv : Candidate v Z) (same : defect w z=defect v Z) : w=v ∧ z=Z := by
  have cw := (lift_candidate hd hw).1
  have cv := (lift_candidate hd hv).1
  rw [same] at cw
  have eq := cw.trans cv.symm
  unfold discrepancy at eq
  have mod : Nat.ModEq (2^(2*d+2)) (chunk w 0 (2*d+2)) (chunk v 0 (2*d+2)) := by
    apply Nat.modEq_of_dvd
    refine ⟨(Z:ℤ)-z,?_⟩
    push_cast; linear_combination eq
  have bits := bits_from_chunk w v 0 (2*d+2) mod
  have words : w=v := by
    funext i
    apply Fin.ext
    simpa [bit,i.isLt] using bits i i.isLt
  refine ⟨words,?_⟩
  rw [words] at eq
  have ident : (2:ℤ)^(2*d+2)*z=2^(2*d+2)*Z := by linarith only [eq]
  exact_mod_cast mul_left_cancel₀ (by positivity : (2:ℤ)^(2*d+2)≠0) ident

open private advance shifted_monotone from proofs.Antihydra.AcceleratedDouble

theorem actual_candidate {d : ℕ} (hd : 3≤d) : Candidate (actual 0 d) (shifted (2*d+2)) := by
  let z := shifted (2*d+2)
  have known : shifted 1=11 := by decide
  have band := AcceleratedEnvelope.local_band (shifted 1) (2*d+1)
  rw [advance,known,show 1+(2*d+1)=2*d+2 by omega] at band
  have large : 63≤z := (by decide : 63≤shifted 8).trans (shifted_monotone (by omega))
  have back := midpoint (2*d-2) 2
  rw [show 2*d-2+2*2=2*d+2 by omega,show 2*d-2+2=2*d by omega] at back
  change 4*z/9=shifted (2*d) at back
  refine ⟨by rw [bit_actual (by omega)]; decide,by change 7≤4*z/9; omega,?_,?_,?_⟩
  · rw [code_actual]
    unfold orbitPair AcceleratedNeighborDescent.residuePair endpointResidue
    simp only [Nat.zero_add,show 2*(d+1)=2*d+2 by omega]
    change (2^d*(shifted (2*d)-7)%_,2^(d+1)*(z-7)%_) = _
    rw [←back]
  · simpa only [Nat.mul_comm] using band.1
  · simpa only [show 11+1=12 by decide,Nat.mul_comm (3^(2*d+1)) 12] using band.2

theorem actual_zero (d : ℕ) : defect (actual 0 d) (shifted (2*d+2))=0 := by
  have s := AcceleratedSuffix.recent_affine (2*d) 2
  change 4*shifted (2*d+2)=9*shifted (2*d)+AcceleratedSuffix.recent (2*d) 2 at s
  have value : AcceleratedSuffix.recent (2*d) 2=3*OrbitWindow.digit (2*d)+2*OrbitWindow.digit (2*d+1) := by
    simp [AcceleratedSuffix.recent,sum_range_succ]
  have a : OrbitWindow.digit (2*d)≤1 := by unfold OrbitWindow.digit; cases (height (2*d) 8%2==0) <;> decide
  have b : OrbitWindow.digit (2*d+1)≤1 := by unfold OrbitWindow.digit; cases (height (2*d+1) 8%2==0) <;> decide
  rw [value] at s
  unfold defect
  rw [bit_actual (by omega),bit_actual (by omega)]
  simp only [Nat.zero_add]
  omega

/-- Every admissible word agrees with the actual seed for its first d
    rounds, although only its first bit was supplied to the interval test. -/
theorem half_forced {d z : ℕ} (hd : 7≤d) {w : Word (2*d+2)} (h : Candidate w z) :
    ∀ i<d, bit w i=OrbitWindow.digit i := by
  let v := actual 0 d
  let Z := shifted (2*d+2)
  have cw := (lift_candidate hd h).1
  have cv := (lift_candidate hd (actual_candidate (d:=d) (by omega))).1
  rw [actual_zero,mul_zero] at cv
  change discrepancy v 7 Z (2*d+2)=0 at cv
  unfold discrepancy at cw cv
  have cong : Nat.ModEq (2^d) (chunk w 0 (2*d+2)) (chunk v 0 (2*d+2)) := by
    apply Nat.modEq_of_dvd
    refine ⟨(2:ℤ)^(d+2)*((Z:ℤ)-z)+AcceleratedFold.modulus (d+1)*defect w z,?_⟩
    push_cast
    have pw : (2:ℤ)^(2*d+2)=2^d*2^(d+2) := by rw [←pow_add]; congr 1; omega
    rw [pw] at cw cv
    linear_combination cw - cv
  have shape : d+(d+2)=2*d+2 := by omega
  have first := first_bits w v 0 d (d+2) (by simpa only [shape] using cong)
  intro i hi
  simpa only [Nat.zero_add,v,bit_actual (by omega : i<2*d+2)] using first i hi

/-- Requiring the arithmetic two-step residue to match the final bits
    leaves precisely the actual seed-8 trace and terminal height. -/
theorem zero_is_actual {d z : ℕ} (hd : 7≤d) {w : Word (2*d+2)} (h : Candidate w z)
    (zero : defect w z=0) : w=actual 0 d ∧ z=shifted (2*d+2) :=
  same_defect hd h (actual_candidate (by omega)) (zero.trans (actual_zero d).symm)

theorem at_most_four {d : ℕ} (hd : 7≤d) (s : Finset (Word (2*d+2)×ℕ))
    (valid : ∀ p∈s, Candidate p.1 p.2) : s.card≤4 := by
  let f (p : Word (2*d+2)×ℕ) := defect p.1 p.2
  let defects : Finset ℤ := {-3,0,3,6}
  have injective : Set.InjOn f ↑s := by
    intro a ha b hb eq
    have both := same_defect hd (valid a ha) (valid b hb) eq
    exact Prod.ext both.1 both.2
  have subset : s.image f⊆defects := by
    intro e h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have choices := (lift_candidate hd (valid p hp)).2
    simpa [f,defects] using choices
  rw [←card_image_of_injOn injective]
  exact (card_le_card subset).trans (by decide)

private def mask (m : ℕ) : Word 24 := fun i => ⟨(m/2^i.val)%2,Nat.mod_lt _ (by decide)⟩

private theorem witness (w : Word 24) (z : ℕ) (e : ℤ) (one : bit w 0=1) (early : 7≤4*z/9)
    (rp : code (d:=11) w=AcceleratedNeighborDescent.residuePair 11 7 z)
    (lo : 11*3^23≤2^23*z) (hi : 2^23*z+2^23≤12*3^23) (id : defect (d:=11) w z=e) :
    ∃ (v : Word 24) (Z : ℕ), Candidate (d:=11) v Z ∧ defect (d:=11) v Z=e :=
  ⟨w,z,⟨one,early,rp,lo,hi⟩,id⟩

/-- Each of the four defects really occurs in the same first-round
    interval at d=11, so the uniform upper bound cannot be lowered. -/
theorem four_at_eleven : ∀ e ∈ ({-3,0,3,6} : Finset ℤ),
    ∃ (w : Word 24) (z : ℕ), Candidate (d:=11) w z ∧ defect (d:=11) w z=e := by
  intro e he
  simp only [Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact witness (mask 16694647) 132314 _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact witness (mask 11126135) 132386 _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact witness (mask 6761847) 132648 _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact witness (mask 4191607) 132855 _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

#print axioms at_most_four
#print axioms four_at_eleven

#print axioms same_defect
#print axioms half_forced
#print axioms zero_is_actual

end Antihydra.AcceleratedNeighborFour
