import proofs.LogRank.CrossedCubeMoments
import proofs.LogRank.QuadraticDeficitProtocol

/-! A logarithmic interactive protocol with superlinear excess row-product
rank in both orientations. Each player needs one bit of the other's word. -/

namespace LogRank.CrossedCubeProtocol

open Matrix XorCoverProtocol UniversalCompletion MultiplicativeFoldProtocol

variable {I : Type*} [Fintype I]

def bit (I : Type*) : Matrix (I×(I→Bool)) ((I→Bool)×I) ℤ :=
  fun x y ↦ if xor (y.1 x.1) (x.2 y.2) then 1 else 0

theorem binary (I : Type*) (x : I×(I→Bool)) (y : (I→Bool)×I) :
    bit I x y=0 ∨ bit I x y=1 := by unfold bit; split <;> simp

theorem signed (I : Type*) : signMatrix (bit I)=CrossedCubeMoments.crossed I := by
  ext x y
  change phase ((bit I x y : ℤ):Bit) = CubeMomentSharpness.sign (y.1 x.1)*CubeMomentSharpness.sign (x.2 y.2)
  cases a : y.1 x.1 <;> cases b : x.2 y.2 <;> norm_num [a,b,bit,CubeMomentSharpness.sign,phase]

/-- Alice sends her coordinate. Bob sends his coordinate and its requested
word bit. Alice reads her own bit and announces their XOR. -/
theorem protocol (I : Type*) [Fintype I] (d : ℕ) (space : Fintype.card I≤2^d) :
    ∃ p : Protocol (I×(I→Bool)) ((I→Bool)×I),p.cost≤2*d+2 ∧ ∀ x y,p.eval x y=bit I x y := by
  classical
  let A := I×(I→Bool)
  let B := (I→Bool)×I
  let out (j : I) (b : Bool) : Protocol B A := .bob (fun x ↦ xor b (x.2 j)) (.leaf 1) (.leaf 0)
  let send (i j : I) : Protocol B A := .alice (fun y ↦ y.1 i) (out j true) (out j false)
  have reply (i : I) : ∃ q : Protocol B A,q.cost≤d+2 ∧ ∀ y x,q.eval y x=(send i y.2).eval y x :=
    announce d 2 space Prod.snd (send i) (fun _ ↦ by simp [send,out,Protocol.cost])
  choose q bound correct using reply
  obtain ⟨p,cost,ev⟩ := announce d (d+2) space (fun x : A ↦ x.1) (fun i ↦ ResidueProtocol.swap (q i))
    (fun i ↦ (ResidueProtocol.swap_cost _).le.trans (bound i))
  refine ⟨p,by omega,?_⟩
  intro x y
  rw [ev,ResidueProtocol.swap_eval,correct]
  cases a : y.1 x.1 <;> cases b : x.2 y.2 <;> simp [send,out,Protocol.eval,bit,a,b]

end LogRank.CrossedCubeProtocol
