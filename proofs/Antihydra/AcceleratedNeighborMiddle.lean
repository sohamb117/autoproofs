import proofs.Antihydra.AcceleratedNeighborFour

namespace Antihydra.AcceleratedNeighborMiddle

open Finset AcceleratedNeighbor AcceleratedNeighborOrbit AcceleratedNeighborDescent
open AcceleratedNeighborFour AcceleratedDouble

/-- Among the four endpoint candidates the two middle parity bits
    distinguish every pair, without requiring the final two bits. -/
theorem middle_identifies {d z Z : ℕ} (hd : 7≤d) {w v : Word (2*d+2)}
    (hw : Candidate w z) (hv : Candidate v Z)
    (b0 : bit w d=bit v d) (b1 : bit w (d+1)=bit v (d+1)) : w=v ∧ z=Z := by
  have forcedw := half_forced hd hw
  have forcedv := half_forced hd hv
  have initial : chunk w 0 (d+2)=chunk v 0 (d+2) := by
    unfold chunk
    apply sum_congr rfl
    intro i hi
    have bound := mem_range.mp hi
    simp only [Nat.zero_add]
    by_cases below : i<d
    · rw [forcedw i below,forcedv i below]
    by_cases eq : i=d
    · rw [eq,b0]
    · rw [show i=d+1 by omega,b1]
  have a := (lift_candidate hd hw).1
  have b := (lift_candidate hd hv).1
  unfold discrepancy at a b
  have shape : d+2+d=2*d+2 := by omega
  have sp (u : Word (2*d+2)) : chunk u 0 (2*d+2) =
      3^d*chunk u 0 (d+2)+2^(d+2)*chunk u (d+2) d := by
    simpa only [shape,Nat.zero_add] using chunk_split u 0 (d+2) d
  rw [sp w,initial] at a
  rw [sp v] at b
  push_cast at a b
  let P : ℤ := AcceleratedFold.modulus (d+1)
  have pw : (2:ℤ)^(2*d+2)=2^d*4*2^d := by
    rw [show 2*d+2=d+2+d by omega,pow_add,pow_add]; ring
  have pq : (2:ℤ)^(d+2)=2^d*4 := by rw [pow_add]; ring
  rw [pw,pq] at a b
  have scaled : (2:ℤ)^d*(P*(defect w z-defect v Z))=
      2^d*(4*(2^d*((z:ℤ)-Z)-(chunk w (d+2) d:ℤ)+chunk v (d+2) d)) := by
    dsimp [P]; linear_combination b - a
  have small := mul_left_cancel₀ (by positivity : (2:ℤ)^d≠0) scaled
  have prod : (4:ℤ)∣P*(defect w z-defect v Z) := ⟨_,small⟩
  have cp : IsCoprime (4:ℤ) P := by
    apply Nat.Coprime.isCoprime
    have c := (Nat.coprime_sub_self_left (Nat.pow_le_pow_left (by decide : 2≤3) (d+1))).mpr
      (((by decide : Nat.Coprime 3 2).pow_left (d+1)).pow_right (d+1))
    exact (c.of_dvd_right (pow_dvd_pow 2 (by omega : 2≤d+1))).symm
  have div := cp.dvd_of_dvd_mul_left prod
  have ww := (lift_candidate hd hw).2
  have vv := (lift_candidate hd hv).2
  exact same_defect hd hw hv (by omega)

/-- A candidate which extends to a compatible word two neighboring
    scales later has to be the actual seed trace and the actual endpoint. -/
theorem two_scale_extension {d z Z : ℕ} (hd : 7≤d) {w : Word (2*d+2)}
    {v : Word (2*(d+2)+2)} (hw : Candidate w z) (hv : Candidate v Z)
    (extend : ∀ i<2*d+2, bit w i=bit v i) :
    w=actual 0 d ∧ z=shifted (2*d+2) := by
  apply middle_identifies hd hw (actual_candidate (by omega))
  · rw [extend d (by omega),half_forced (by omega : 7≤d+2) hv d (by omega),
      bit_actual (by omega),Nat.zero_add]
  · rw [extend (d+1) (by omega),half_forced (by omega : 7≤d+2) hv (d+1) (by omega),
      bit_actual (by omega),Nat.zero_add]

#print axioms middle_identifies
#print axioms two_scale_extension

end Antihydra.AcceleratedNeighborMiddle
