import proofs.Antihydra.AcceleratedNeighborOrbit

namespace Antihydra.AcceleratedNeighborIntervals

open Finset AcceleratedFold AcceleratedFoldCRT AcceleratedNeighbor

def period (d : ℕ) := modulus d*modulus (d+1)

def numericalPair {d : ℕ} (hd : 0<d) (u r : ℕ) (x : Fin (period d)) : ℕ×ℕ :=
  let p := residuePair hd u r x
  (p.1.val,p.2.val)

def endpoints {d : ℕ} (hd : 0<d) (u r t : ℕ) :=
  univ.filter (fun x : Fin (period d) => numericalPair hd u r x ∈ possible d t)

theorem endpoints_le {d : ℕ} (hd : 0<d) (u r t : ℕ) :
    (endpoints hd u r t).card≤(possible d t).card := by
  have inj : Function.Injective (numericalPair hd u r) := by
    intro a b eq
    apply (pair_bijective hd u r).1
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  rw [←card_image_of_injective (endpoints hd u r t) inj]
  apply card_le_card
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact (mem_filter.mp hx).2

/-- Starting positions of cyclic intervals of K consecutive numerical
    endpoints containing a pair compatible with a low binary word. -/
def hitStarts {d : ℕ} (hd : 0<d) (u r t K : ℕ) :=
  ((endpoints hd u r t) ×ˢ (range K)).image (fun z =>
    (z.1.val+period d-z.2%period d)%period d)

theorem starts_le {d : ℕ} (hd : 0<d) (u r t K : ℕ) :
    (hitStarts hd u r t K).card≤K*(possible d t).card := by
  unfold hitStarts
  apply card_image_le.trans
  rw [card_product,card_range,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (endpoints_le hd u r t)

private theorem modulus_lower {d : ℕ} (hd : 0<d) : 3^d≤3*modulus d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have := Nat.pow_le_pow_left (by decide : 2≤3) j
  unfold modulus
  rw [pow_succ,pow_succ]
  omega

private theorem period_lower {d : ℕ} (hd : 0<d) : 3^(2*d+2)≤27*period d := by
  have h := Nat.mul_le_mul (modulus_lower hd) (modulus_lower (by omega : 0<d+1))
  unfold period
  rw [show 2*d+2=(d+(d+1))+1 by omega,pow_succ,pow_add]
  nlinarith only [h]

/-- Even after covering a real seed-sized window of numerical endpoints,
    the fraction of full-period translations that encounter any possible
    one-third-density trace still decays exponentially. -/
theorem interval_fraction {d t K C : ℕ} (hd : 0<d) (ht : t<d) (threshold : 3*t≤2*d+2)
    (width : K*2^(2*d+2)≤C*3^(2*d+2)) (u r : ℕ) :
    (hitStarts hd u r t K).card^3 * 32^(2*d+2) ≤
      (27*C*period d)^3 * 27^(2*d+2) := by
  let n := 2*d+2
  let e := n-t
  let B := (possible d t).card
  let H := (hitStarts hd u r t K).card
  have hb : B*2^e ≤ 3^n := joint_bound ht
  have hk : H≤K*B := starts_le hd u r t K
  have hp : 3^n≤27*period d := period_lower hd
  have both : H*2^(n+e)≤(27*C*period d)*3^n := by
    calc H*2^(n+e) ≤ (K*B)*2^(n+e) := Nat.mul_le_mul_right _ hk
         _ = (K*2^n)*(B*2^e) := by rw [pow_add]; ring
         _ ≤ (C*3^n)*3^n := Nat.mul_le_mul width hb
         _ ≤ (C*(27*period d))*3^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
         _ = _ := by ring
  have exponent : 5*n≤(n+e)*3 := by dsimp [n,e] at *; omega
  have small : 32^n≤((2:ℕ)^(n+e))^3 := by
    calc 32^n = (2^5)^n := by rfl
         _ = 2^(5*n) := (pow_mul ..).symm
         _ ≤ 2^((n+e)*3) := Nat.pow_le_pow_right (by decide) exponent
         _ = _ := pow_mul .. 
  change H^3*32^n≤(27*C*period d)^3*27^n
  calc H^3*32^n ≤ H^3*(2^(n+e))^3 := Nat.mul_le_mul_left _ small
       _ = (H*2^(n+e))^3 := (mul_pow ..).symm
       _ ≤ ((27*C*period d)*3^n)^3 := Nat.pow_le_pow_left both 3
       _ = (27*C*period d)^3*27^n := by
         rw [mul_pow,←pow_mul (3:ℕ),Nat.mul_comm n 3,pow_mul]; rfl

open AcceleratedDouble AcceleratedNeighborOrbit OrbitWindow
open private shifted_monotone from proofs.Antihydra.AcceleratedDouble

def seedWidth (d : ℕ) := 8*3^(2*d+2)/2^(2*d+2)

/-- The actual endpoint index is in the initial interval of width seedWidth.
    A sparse prefix therefore forces the specific interval at translation zero
    to meet the possible-residue set for its numerical endpoint modulo nine. -/
theorem seed_hits_zero {d t : ℕ} (hd : 3≤d) (low : evens (2*d+2)≤t) :
    0∈hitStarts (by omega : 0<d) 7 (shifted (2*d+2)%9) t (seedWidth d) := by
  let n := 2*d+2
  let z := shifted n
  let x := z/9-7
  let r := z%9
  have large : 63≤z := by
    have earlier : 63≤shifted 8 := by decide
    exact earlier.trans (shifted_monotone (by dsimp [n]; omega))
  have rep : z=9*(x+7)+r := by dsimp [x,r]; omega
  have back : 4*z/9=shifted (2*d) := by
    have eq := midpoint (2*d-2) 2
    dsimp [z,n]
    simpa only [show 2*d-2+2*2=2*d+2 by omega,show 2*d-2+2=2*d by omega] using eq
  have growth := (scaled_bounds n).2
  change 2^n*z+2^n≤8*3^n at growth
  have lower : 3^n≤27*period d := period_lower (by omega)
  have power : 256≤(2:ℕ)^n :=
    Nat.pow_le_pow_right (by decide : 1≤2) (show 8≤n by dsimp [n]; omega)
  have zp : z<period d := by
    have scale := Nat.mul_le_mul_right z power
    omega
  have xp : x<period d := (show x≤z by dsimp [x]; omega).trans_lt zp
  have index : x<seedWidth d := by
    have pos : 0<2^n := by positivity
    have step : z+1≤8*3^n/2^n := (Nat.le_div_iff_mul_le pos).mpr (by
      rw [Nat.add_mul,one_mul,Nat.mul_comm z]; exact growth)
    change x<8*3^n/2^n; dsimp [x]; omega
  let i : Fin (period d) := ⟨x,xp⟩
  have a : previousRaw d 7 r x=endpointResidue 0 d := by
    change 2^d*(4*x+3*7+4*r/9)=2^d*(shifted (0+2*d)-shifted 0)
    rw [Nat.zero_add,←back]
    change 2^d*(4*x+3*7+4*r/9)=2^d*(4*z/9-7)
    congr 1; omega
  have b : currentRaw d 7 r x=endpointResidue 0 (d+1) := by
    change 2^(d+1)*(9*x+8*7+r)=2^(d+1)*(shifted (0+2*(d+1))-shifted 0)
    rw [show 0+2*(d+1)=n by dsimp [n]; omega]
    change 2^(d+1)*(9*x+8*7+r)=2^(d+1)*(z-7)
    congr 1; omega
  have obs : numericalPair (by omega : 0<d) 7 r i=orbitPair 0 d := by
    change (previousRaw d 7 r x%_,currentRaw d 7 r x%_) = _
    rw [a,b]; rfl
  have mem : i∈endpoints (by omega : 0<d) 7 r t := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [obs,←code_actual]
    apply mem_image.mpr
    refine ⟨actual 0 d,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have eq := actual_weight 0 d
    simp only [Nat.zero_add,show evens 0=0 from rfl] at eq
    omega
  apply mem_image.mpr
  refine ⟨(i,x),mem_product.mpr ⟨mem,mem_range.mpr index⟩,?_⟩
  change (x+period d-x%period d)%period d=0
  rw [Nat.mod_eq_of_lt xp,show x+period d-x=period d by omega,Nat.mod_self]

theorem seed_interval_fraction {d : ℕ} (hd : 3≤d) (r : ℕ) :
    (hitStarts (by omega : 0<d) 7 r ((2*d+2)/3) (seedWidth d)).card^3 * 32^(2*d+2)
      ≤ (216*period d)^3*27^(2*d+2) := by
  exact interval_fraction (by omega) (by omega) (by omega) (Nat.div_mul_le_self _ _) 7 r

/-- Excluding the single translation zero at the preceding even length
    also covers the immediately following odd prefix. -/
theorem consecutive_safe {d : ℕ} (hd : 3≤d)
    (clear : 0∉hitStarts (by omega : 0<d) 7 (shifted (2*d+2)%9)
      ((2*d+2)/3) (seedWidth d)) :
    2*d+2≤3*evens (2*d+2) ∧ 2*d+3≤3*evens (2*d+3) := by
  have count : (2*d+2)/3<evens (2*d+2) := by
    by_contra! low
    exact clear (seed_hits_zero hd low)
  have grow : evens (2*d+2)≤evens (2*d+3) := by
    change evens (2*d+2)≤evens ((2*d+2)+1)
    exact Nat.le_add_right _ _
  omega

#print axioms seed_hits_zero
#print axioms seed_interval_fraction
#print axioms consecutive_safe

#print axioms interval_fraction

end Antihydra.AcceleratedNeighborIntervals
