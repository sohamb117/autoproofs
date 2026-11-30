import proofs.Antihydra.AcceleratedNeighborUnique
import proofs.Antihydra.AcceleratedNeighborIntervals
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

namespace Antihydra.AcceleratedNeighborDescent

open Finset AcceleratedFold AcceleratedFoldReduce AcceleratedFoldCRT AcceleratedNeighbor

def chunk {n : ℕ} (w : Word n) (s L : ℕ) :=
  ∑ i ∈ range L, AcceleratedFold.weight L i * bit w (s+i)

theorem chunk_succ {n : ℕ} (w : Word n) (s L : ℕ) :
    chunk w s (L+1)=3*chunk w s L+2^L*bit w (s+L) := by
  simp only [chunk,sum_range_succ,AcceleratedFold.weight,Nat.add_sub_cancel,Nat.sub_self,
    pow_zero,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [show L-i=(L-1-i)+1 by omega,pow_succ]; ring

theorem chunk_split {n : ℕ} (w : Word n) (s a b : ℕ) :
    chunk w s (a+b)=3^b*chunk w s a+2^a*chunk w (s+a) b := by
  induction b with
  | zero => simp [chunk]
  | succ b ih =>
    rw [←Nat.add_assoc,chunk_succ,ih,chunk_succ,pow_succ,pow_add,Nat.add_assoc]
    ring

private theorem val_raw {n D : ℕ} (w : Word n) :
    value (fun i : Fin D => bit w i+bit w (D+i))=chunk w 0 D+chunk w D D := by
  simp only [value,Nat.add_mul,sum_add_distrib,chunk,Nat.zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => bit w i*AcceleratedFold.weight D i) D,
    Fin.sum_univ_eq_sum_range (fun i => bit w (D+i)*AcceleratedFold.weight D i) D]
  simp only [Nat.mul_comm]

def discrepancy {n : ℕ} (w : Word n) (u z L : ℕ) : ℤ :=
  (2:ℤ)^L*z-3^L*u-chunk w 0 L

private theorem folded_divides {n D u z : ℕ} (w : Word n) (start : u≤z)
    (cong : Nat.ModEq (modulus D) (value (fun i : Fin D => bit w i+bit w (D+i)))
       (2^D*(z-u))) :
    (modulus D : ℤ) ∣ discrepancy w u z (2*D) := by
  rw [val_raw] at cong
  have eq : Nat.ModEq (modulus D) (3^D) (2^D) :=
    Nat.modEq_sub (Nat.pow_le_pow_left (by decide : 2≤3) D)
  have add := cong.mul_left (2^D)
  have arg : Nat.ModEq (modulus D) (3^(2*D)*u+chunk w 0 (2*D)) (2^(2*D)*z) := by
    rw [show 2*D=D+D by omega,chunk_split,pow_add,pow_add,Nat.zero_add]
    have eq₁ := (eq.mul eq).mul_right u
    have eq₂ := (eq.mul_right (chunk w 0 D)).add (Nat.ModEq.refl (2^D*chunk w D D))
    calc 3^D*3^D*u+(3^D*chunk w 0 D+2^D*chunk w D D) ≡
            2^D*2^D*u+(2^D*chunk w 0 D+2^D*chunk w D D) [MOD modulus D] := eq₁.add eq₂
         _ = 2^D*2^D*u+2^D*(chunk w 0 D+chunk w D D) := by ring
         _ ≡ 2^D*2^D*u+2^D*(2^D*(z-u)) [MOD modulus D] := add.add_left _
         _ = _ := by
           have h : z=u+(z-u) := by omega
           conv_rhs => rw [h]
           ring
  have h := arg.dvd
  simpa only [discrepancy,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    sub_add_eq_sub_sub] using h

def residuePair (d u z : ℕ) :=
  (2^d*(4*z/9-u)%modulus d,2^(d+1)*(z-u)%modulus (d+1))

def defect {d : ℕ} (w : Word (2*d+2)) (z : ℕ) : ℤ :=
  (4:ℤ)*z-9*(↑(4*z/9):ℤ)-3*bit w (2*d)-2*bit w (2*d+1)

/-- The two Kronecker congruences lift to a relation with one integer
    parameter; the only local error is the two-bit suffix discrepancy. -/
theorem lift_defect {d u z : ℕ} (w : Word (2*d+2)) (early : u≤4*z/9)
    (same : code w=residuePair d u z) :
    ∃ l : ℤ, discrepancy w u z (2*d+2)=
      (modulus (d+1):ℤ)*((2:ℤ)^d*defect w z+3*modulus d*l) ∧
      (3:ℤ)∣(2:ℤ)^d*defect w z+(modulus (d+1):ℤ)*l := by
  have grow : u≤z := by omega
  have a := folded_divides w early (show Nat.ModEq (modulus d) _ _ from congrArg Prod.fst same)
  have b := folded_divides w grow
    (show Nat.ModEq (modulus (d+1)) _ _ from congrArg Prod.snd same)
  rw [show 2*(d+1)=2*d+2 by omega] at b
  let x := discrepancy w u (4*z/9) (2*d)
  let y := discrepancy w u z (2*d+2)
  let e := defect w z
  let q : ℤ := modulus d
  let p : ℤ := modulus (d+1)
  let v : ℤ := 2^d
  have rec : y=9*x+v^2*e := by
    dsimp [x,y,v,e,discrepancy,defect]
    simp only [chunk_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.zero_add]
    have sq : (2:ℤ)^(2*d)=(2^d)^2 := by rw [Nat.mul_comm,pow_mul]
    simp only [pow_add,sq,pow_one,pow_succ]
    ring
  have rel : p=3*q+v := by
    dsimp [p,q,v,modulus]
    have old := Nat.pow_le_pow_left (by decide : 2≤3) d
    have new := Nat.pow_le_pow_left (by decide : 2≤3) (d+1)
    rw [Nat.cast_sub new,Nat.cast_sub old]
    push_cast [pow_succ]
    ring
  have cp : IsCoprime p v := by
    change IsCoprime (modulus (d+1):ℤ) ((2:ℤ)^d)
    rw [show (2:ℤ)^d=(↑(2^d:ℕ):ℤ) by norm_cast]
    apply Nat.Coprime.isCoprime
    have c := (Nat.coprime_sub_self_left (Nat.pow_le_pow_left (by decide : 2≤3) (d+1))).mpr
      (((by decide : Nat.Coprime 3 2).pow_left (d+1)).pow_right (d+1))
    exact c.of_dvd_right (pow_dvd_pow _ (by omega))
  obtain ⟨k,hk⟩ := (show q∣x from a)
  have dy : p∣y := b
  have prod : p∣v*(3*k-v*e) := by
    have rhs : v*(3*k-v*e)=p*(3*k)-y := by rw [rec,hk,rel]; ring
    rw [rhs]
    exact dvd_sub (dvd_mul_right _ _) dy
  obtain ⟨l,hl⟩ := cp.dvd_of_dvd_mul_left prod
  refine ⟨l,?_,k,?_⟩
  · change y=p*(v*e+3*q*l)
    linear_combination rec + 9*hk + 3*q*hl - (v*e)*rel
  · change v*e+p*l=3*k
    omega

private theorem bounded_bit {n : ℕ} (w : Word n) (i : ℕ) : bit w i≤1 := by
  unfold bit
  split
  next h => have := (w ⟨i,h⟩).isLt; omega
  next => decide

theorem chunk_bound {n : ℕ} (w : Word n) (s L : ℕ) : chunk w s L+2^L≤3^L := by
  induction L with
  | zero => simp [chunk]
  | succ L ih =>
    have a := Nat.mul_le_mul_left (2^L) (bounded_bit w (s+L))
    rw [chunk_succ,pow_succ,pow_succ]
    omega

/-- The initial bit is one and the next shifted height is eleven.
    This confines the numerator discrepancy to two thirds of the
    full scale, even for an arbitrary binary continuation. -/
private theorem anchored_bound {d z : ℕ} (w : Word (2*d+2)) (one : bit w 0=1)
    (lo : 11*3^(2*d+1)≤2^(2*d+1)*z)
    (hi : 2^(2*d+1)*z+2^(2*d+1)≤12*3^(2*d+1)) :
    |discrepancy w 7 z (2*d+2)|≤6*((3:ℤ)^d)^2 := by
  let L := 2*d+1
  have lim := chunk_bound w 1 L
  have ci : chunk w 0 1=1 := by rw [chunk_succ]; simp [chunk,one]
  have ind := chunk_split w 0 1 L
  rw [ci] at ind
  simp only [Nat.zero_add,Nat.one_mul,mul_one,pow_one] at ind
  have dec : discrepancy w 7 z (2*d+2)=
      2*((2:ℤ)^L*z-11*(3:ℤ)^L-(chunk w 1 L:ℤ)) := by
    unfold discrepancy
    have shape : 1+L=2*d+2 := by dsimp [L]; omega
    rw [shape] at ind
    rw [ind]
    push_cast
    change 2^(L+1)*(z:ℤ)-3^(L+1)*7-((3:ℤ)^L+2*(chunk w 1 L:ℤ))=_
    rw [pow_succ,pow_succ]; ring
  change 11*3^L≤2^L*z at lo
  change 2^L*z+2^L≤12*3^L at hi
  have lo' : 11*(3:ℤ)^L≤2^L*z := by exact_mod_cast lo
  have hi' : (2:ℤ)^L*z+2^L≤12*3^L := by exact_mod_cast hi
  have lim' : (chunk w 1 L:ℤ)+2^L≤3^L := by exact_mod_cast lim
  have cs : (0:ℤ)≤chunk w 1 L := by positivity
  have pow : (3:ℤ)^L=(3^d)^2*3 := by dsimp [L]; rw [pow_succ,Nat.mul_comm 2 d,pow_mul]
  rw [dec,abs_le]
  rw [pow] at lo' hi' lim'
  constructor <;> linarith [show (0:ℤ)≤2^L by positivity]

private theorem power_margin {d : ℕ} (hd : 7≤d) : 16*2^d≤3^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ,pow_succ]; omega

private theorem margin {d : ℕ} (hd : 7≤d) :
    6*((3:ℤ)^d)^2+8*(modulus (d+1):ℤ)*2^d<
      3*(modulus (d+1):ℤ)*(modulus d:ℤ) := by
  let T : ℤ := 3^d
  let V : ℤ := 2^d
  have power : 16*V≤T := by dsimp [T,V]; exact_mod_cast power_margin hd
  have q : (modulus d:ℤ)=T-V := by
    dsimp [modulus,T,V]
    rw [Nat.cast_sub (Nat.pow_le_pow_left (by decide : 2≤3) d)]; push_cast; rfl
  have p : (modulus (d+1):ℤ)=3*T-2*V := by
    dsimp [modulus,T,V]
    rw [Nat.cast_sub (Nat.pow_le_pow_left (by decide : 2≤3) (d+1))]
    push_cast [pow_succ]; ring
  have vp : 0<V := by dsimp [V]; positivity
  have tp : 0<T := by dsimp [T]; positivity
  change 6*T^2+8*(modulus (d+1):ℤ)*V<_
  rw [q,p]
  nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr power),mul_pos tp vp,sq_nonneg V]

/-- In the band fixed by the first round, every compatible word and
    endpoint has one of only four possible two-round defects. -/
theorem four_defects {d z : ℕ} (hd : 7≤d) (w : Word (2*d+2)) (one : bit w 0=1)
    (early : 7≤4*z/9) (same : code w=residuePair d 7 z)
    (lo : 11*3^(2*d+1)≤2^(2*d+1)*z)
    (hi : 2^(2*d+1)*z+2^(2*d+1)≤12*3^(2*d+1)) :
    discrepancy w 7 z (2*d+2)=(modulus (d+1):ℤ)*(2:ℤ)^d*defect w z ∧
      (defect w z= -3 ∨ defect w z=0 ∨ defect w z=3 ∨ defect w z=6) := by
  obtain ⟨l,lift,div⟩ := lift_defect w early same
  let E := defect w z
  let X := discrepancy w 7 z (2*d+2)
  let P : ℤ := modulus (d+1)
  let Q : ℤ := modulus d
  let V : ℤ := 2^d
  have eq : X=P*(V*E+3*Q*l) := lift
  have ppos : 0<P := by dsimp [P]; exact_mod_cast modulus_pos (by omega : 0<d+1)
  have qpos : 0<Q := by dsimp [Q]; exact_mod_cast modulus_pos (by omega : 0<d)
  have vpos : 0<V := by dsimp [V]; positivity
  have bounds : -5≤E ∧ E≤8 := by
    have a := bounded_bit w (2*d)
    have b := bounded_bit w (2*d+1)
    dsimp [E,defect]; omega
  have eabs : |E|≤8 := abs_le.mpr (by omega)
  have mulabs : |P*(V*E)|≤8*P*V := by
    rw [abs_mul,abs_mul,abs_of_pos ppos,abs_of_pos vpos]
    calc P*(V*|E|)≤P*(V*8) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left eabs vpos.le) ppos.le
         _ = _ := by ring
  have mag : |X|≤6*((3:ℤ)^d)^2 := anchored_bound w one lo hi
  have gap : 6*((3:ℤ)^d)^2+8*P*V<3*P*Q := margin hd
  have h : |3*P*Q*l|<3*P*Q := by
    calc |3*P*Q*l| = |X-P*(V*E)| := by rw [eq]; ring_nf
         _ ≤ |X|+|P*(V*E)| := abs_sub _ _
         _ < _ := (add_le_add mag mulabs).trans_lt gap
  have lzero : l=0 := by
    by_contra ne
    have outside : 1≤|l| := by have := abs_pos.mpr ne; omega
    have pp : 0<3*P*Q := by positivity
    rw [abs_mul,abs_of_pos pp] at h
    have lower := mul_le_mul_of_nonneg_left outside pp.le
    omega
  rw [lzero,mul_zero,add_zero] at div lift
  have cop : IsCoprime (3:ℤ) V := by
    dsimp [V]
    exact (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by decide⟩).pow_right
  have multiple : (3:ℤ)∣E := cop.dvd_of_dvd_mul_left div
  refine ⟨by rw [lift]; ring,?_⟩
  change E= -3 ∨ E=0 ∨ E=3 ∨ E=6
  omega

#print axioms four_defects

#print axioms lift_defect

end Antihydra.AcceleratedNeighborDescent
