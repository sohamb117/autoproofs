import proofs.LogRank.TwoMessageProtocol

/-! When at most one block varies in each column, Bob can send its
index and Alice can send its local pattern. Covariance under grouping
can be checked on the individual signed features. -/

namespace LogRank.SignedCovarianceBlocks

open Finset UniversalCompletion XorCoverProtocol ResidueProtocol

variable {X Y I : Type*} [Fintype I] {T : I→Type*} [∀ i,Fintype (T i)]

/-- A block varies when some row differs from its baseline contribution
in the given column. -/
def Varies (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ) (y : Y) (i : I) : Prop :=
  ∃ x,H i (pat i x) y≠H i (pat i base) y

/-- The deterministic public output costs one bit after the column's
block and the row's local pattern have been named. Constant columns
can use any block, and an empty block set needs only the output bit. -/
theorem protocol (M : Matrix X Y ℤ) (base : X) (pat : ∀ i,X→T i) (H : ∀ i,T i→Y→ℤ)
    (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (unique : ∀ y i j,Varies base pat H y i → Varies base pat H y j → i=j)
    (a d : ℕ) (blocks : Fintype.card I≤2^a) (patterns : ∀ i,Fintype.card (T i)≤2^d) :
    ∃ p : Protocol X Y,p.cost≤a+d+1 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  by_cases any : Nonempty I
  · have pick (y : Y) : ∃ i,∀ j,j≠i → ∀ x,H j (pat j x) y=H j (pat j base) y := by
      by_cases changes : ∃ i,Varies base pat H y i
      · obtain ⟨i,hi⟩ := changes
        exact ⟨i,fun j ne x ↦ by_contra (fun diff ↦ ne (unique y j i ⟨x,diff⟩ hi))⟩
      · exact ⟨Classical.choice any,fun j _ x ↦ by_contra (fun diff ↦ changes ⟨j,x,diff⟩)⟩
    choose tag rest using pick
    let val (i : I) (t : T i) (y : Y) := M base y+(H i t y-H i (pat i base) y)
    have reduced (x : X) (y : Y) : M x y=val (tag y) (pat (tag y) x) y := by
      have diff : M x y-M base y=∑ j,(H j (pat j x) y-H j (pat j base) y) := by
        rw [decomp,decomp,Finset.sum_sub_distrib]; ring
      rw [Finset.sum_eq_single (tag y)] at diff
      · dsimp [val]; omega
      · intro j _ ne
        rw [rest y j ne x,sub_self]
      · simp
    let out (i : I) (t : T i) : Protocol X Y := .bob (fun y ↦ decide (val i t y=1)) (.leaf 1) (.leaf 0)
    have second (i : I) := announce d 1 (patterns i) (pat i) (out i) (fun _ ↦ le_rfl)
    choose q costQ evalQ using second
    obtain ⟨p,cost,eval⟩ := announce a (d+1) blocks tag (fun i ↦ swap (q i))
      (fun i ↦ by simpa only [swap_cost] using costQ i)
    refine ⟨swap p,by rw [swap_cost]; omega,?_⟩
    intro x y
    rw [swap_eval,eval,swap_eval,evalQ]
    have eqn := reduced x y
    rcases binary x y with h|h <;> simp [out,Protocol.eval,←eqn,h]
  · letI : IsEmpty I := not_nonempty_iff.mp any
    let out : Protocol X Y := .bob (fun y ↦ decide (M base y=1)) (.leaf 1) (.leaf 0)
    refine ⟨out,by change 1≤_; omega,?_⟩
    intro x y
    have same : M x y=M base y := by simp [decomp]
    rcases binary base y with h|h <;> simp [out,Protocol.eval,same,h]

/-- Unnormalized integer covariance, avoiding a denominator when the
set of rows is empty. -/
def covariance {Z : Type*} [Fintype Z] (f g : Z→ℤ) : ℤ :=
  (Fintype.card Z:ℤ)*(∑ x,f x*g x)-(∑ x,f x)*(∑ x,g x)

private theorem covariance_sum_left {Z U : Type*} [Fintype Z] [Fintype U]
    (f : U→Z→ℤ) (g : Z→ℤ) (c : U→ℤ) :
    covariance (fun x ↦ ∑ i,c i*f i x) g=∑ i,c i*covariance (f i) g := by
  have mixed : (∑ x,(∑ i,c i*f i x)*g x)=∑ i,c i*∑ x,f i x*g x := by
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  have first : (∑ x,∑ i,c i*f i x)=∑ i,c i*∑ x,f i x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  unfold covariance
  rw [mixed,first,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)

private theorem covariance_symm {Z : Type*} [Fintype Z] (f g : Z→ℤ) :
    covariance f g=covariance g f := by simp [covariance,mul_comm]

/-- Signed local contributions inherit zero cross-covariance from
their underlying coordinates. Signs and integer multiplicities may be
absorbed into the arbitrary coefficients c and d. -/
theorem grouped_uncorrelated {Z U V : Type*} [Fintype Z] [Fintype U] [Fintype V]
    (f : U→Z→ℤ) (g : V→Z→ℤ) (c : U→ℤ) (d : V→ℤ)
    (independent : ∀ i j,covariance (f i) (g j)=0) :
    covariance (fun x ↦ ∑ i,c i*f i x) (fun x ↦ ∑ j,d j*g j x)=0 := by
  rw [covariance_sum_left]
  apply Finset.sum_eq_zero
  intro i _
  rw [covariance_symm,covariance_sum_left]
  have zero (j : V) : covariance (g j) (f i)=0 := (covariance_symm ..).trans (independent i j)
  simp [zero]

end LogRank.SignedCovarianceBlocks
