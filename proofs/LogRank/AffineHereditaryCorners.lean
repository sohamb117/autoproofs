import proofs.LogRank.AffineLineProtocol
import proofs.LogRank.DensePrimeDescent
import proofs.LogRank.DensePrimeProtocol

/-! Although a constant-density corner need not exist, every restriction
of the masked-line matrix has a rank-halving corner of inverse-polynomial
density, unless its rank in some prime field is at most one. -/

namespace LogRank.AffineHereditaryCorners

open Matrix RankCutProtocol DensePrimeProtocol AffineLineMatrix UniversalCompletion

private theorem round_power (x : ℕ) (hx : 1<x) : 2^(Nat.clog 2 x)≤2*x := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) hx
  change 2^(Nat.clog 2 x-1)<x at h
  have pos := Nat.clog_pos (by decide : 1<2) hx
  have e : Nat.clog 2 x=(Nat.clog 2 x-1)+1 := by omega
  calc
    _ = 2^(Nat.clog 2 x-1)*2 := by conv_lhs => rw [e,pow_succ]
    _ ≤ 2*x := by omega

theorem hereditary {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset (Line F)) (disj : Disjoint A B) :
    Corners (matrix A B) (8*(Fintype.card F)^2*(Fintype.card F+1)) 2 1 := by
  classical
  let m := Fintype.card F
  let M := matrix A B
  let b := Nat.clog 2 (m^2)+Nat.clog 2 (m+1)+1
  obtain ⟨p,cost,eval⟩ := AffineLineProtocol.logarithmic A B disj
  have hm : 1<m := Fintype.one_lt_card
  have power : 2^b≤8*m^2*(m+1) := by
    have prod := Nat.mul_le_mul (round_power (m^2) (by nlinarith)) (round_power (m+1) (by omega))
    dsimp only [b]
    rw [pow_succ,pow_add]
    nlinarith
  intro P Q hard
  have work : Works M P Q b :=
    ⟨p.restrict Subtype.val Subtype.val,by simpa only [Protocol.cost_restrict] using cost,
      fun x y ↦ (Protocol.eval_restrict ..).trans (eval x.val y.val)⟩
  obtain ⟨L,l,S,s,density,low⟩ := DensePrimeDescent.terminal_corner M P Q b work
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  have cap := (under_real M two L S).trans low
  have gap := hard two
  exact ⟨L,l,S,s,density.trans (Nat.mul_le_mul_right _ power),two,by dsimp only [M] at *; omega⟩

end LogRank.AffineHereditaryCorners
