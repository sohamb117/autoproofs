import proofs.LogRank.CancellationBarrier
import proofs.LogRank.SignedPivot

/-! The cancellation example admits a minimum signed representation
whose orientation cost grows linearly with its rank at the root,
even if every term's polarity can be changed before scoring. -/

namespace LogRank.SignedPivotOptimalBarrier

open Finset Matrix CancellationBarrier SignedPivot

def row (n : ℕ) : BasisIndex n→Row n→Bool
  | .inl i,.inl x | .inr i,.inl x => decide (i∈x)
  | .inl i,.inr j => decide (j=i)
  | .inr _,.inr _ => false

def col (n : ℕ) : BasisIndex n→SlimCol n→Bool
  | .inl i,.inr y | .inr i,.inr y => decide (i∈y)
  | .inl i,.inl j => decide (i=j)
  | .inr _,.inl _ => false

def neg (n : ℕ) : BasisIndex n→Bool
  | .inl _ => false
  | .inr _ => true

/-- The scored masks represent the original integer matrix exactly. -/
theorem value_eq (n : ℕ) (x : Row n) (y : SlimCol n) :
    value (row n) (col n) (neg n) x y = slim ℤ n x y := by
  have left (i : BasisIndex n) : flag (row n i x)=basis ℤ n x i := by
    cases i <;> cases x <;> simp [row,flag,basis,bit]
  have right (i : BasisIndex n) :
      (if neg n i then (-1:ℤ) else 1)*flag (col n i y)=rightFactor ℤ n i y := by
    cases i <;> cases y <;> simp [col,neg,flag,rightFactor,bit]
    split_ifs <;> decide
  rw [slim_signed_factor,Matrix.mul_apply,value]
  apply Finset.sum_congr rfl
  intro i _
  rw [← left,← right]
  ring

def stringRows (n : ℕ) : Finset (Row n) := Finset.univ.map Function.Embedding.inl

def stringCols (n : ℕ) : Finset (SlimCol n) := Finset.univ.map Function.Embedding.inr

private theorem half (n : ℕ) (i : I n) (a : Bool) :
    2*(univ.filter (fun t : Finset (I n) ↦ decide (i∈t)=a)).card=2^n := by
  classical
  let yes := univ.filter (fun t : Finset (I n) ↦ i∈t)
  let no := univ.filter (fun t : Finset (I n) ↦ i∉t)
  have flip : yes.card=no.card := by
    apply Finset.card_nbij' (fun t ↦ tᶜ) (fun t ↦ tᶜ)
    · intro t h
      simpa [yes,no] using h
    · intro t h
      simpa [yes,no] using h
    · intro t _
      exact compl_compl _
    · intro t _
      exact compl_compl _
  have total := Finset.filter_card_add_filter_neg_card_eq_card
    (s:=(univ : Finset (Finset (I n)))) (fun t ↦ i∈t)
  change yes.card+no.card=_ at total
  rw [Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at total
  cases a
  · change 2*(univ.filter (fun t : Finset (I n) ↦ decide (i∈t)=false)).card=_
    simp only [decide_eq_false_iff_not]
    change 2*no.card=_
    omega
  · simp only [decide_eq_true_eq]
    change 2*yes.card=_
    omega

private theorem row_half (n : ℕ) (i : BasisIndex n) (a : Bool) :
    2*((stringRows n).filter (fun x ↦ row n i x=a)).card=(stringRows n).card := by
  cases i with
  | inl i => simpa [stringRows,Finset.filter_map,Function.comp_def,row] using half n i a
  | inr i => simpa [stringRows,Finset.filter_map,Function.comp_def,row] using half n i a

private theorem col_half (n : ℕ) (i : BasisIndex n) (a : Bool) :
    2*((stringCols n).filter (fun y ↦ col n i y=a)).card=(stringCols n).card := by
  cases i with
  | inl i => simpa [stringCols,Finset.filter_map,Function.comp_def,col] using half n i a
  | inr i => simpa [stringCols,Finset.filter_map,Function.comp_def,col] using half n i a

/-- Both marginals of each coordinate are exactly balanced on the
string block, for every polarity. Its normalized mass is n/2. -/
theorem strings (n : ℕ) (sign : BasisIndex n→Bool) :
    2*mass (row n) (col n) sign (stringRows n) (stringCols n) =
      n*((stringRows n).card*(stringCols n).card) := by
  let w := weight (row n) (col n) sign (stringRows n) (stringCols n)
  let area := (stringRows n).card*(stringCols n).card
  have equal (i : BasisIndex n) (a : Bool) : 4*w i a=area := by
    dsimp only [w,weight,area]
    rw [← row_half n i a,← col_half n i (colBit (sign i) a)]
    ring
  have mn (i : BasisIndex n) : 4*min (w i false) (w i true)=area := by
    rcases le_total (w i false) (w i true) with h|h
    · rw [min_eq_left h,equal]
    · rw [min_eq_right h,equal]
  have eqn : 4*mass (row n) (col n) sign (stringRows n) (stringCols n)=(2*n)*area := by
    change 4*(∑ i,min (w i false) (w i true))=_
    rw [Finset.mul_sum]
    simp only [mn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_fin,two_mul,Nat.cast_id]
  rw [Nat.mul_assoc] at eqn
  change 2*mass (row n) (col n) sign (stringRows n) (stringCols n)=n*area
  omega

private theorem mass_mono {X Y I : Type*} [Fintype I]
    (R : I→X→Bool) (C : I→Y→Bool) (sign : I→Bool)
    {P P' : Finset X} {Q Q' : Finset Y} (hP : P⊆P') (hQ : Q⊆Q') :
    mass R C sign P Q≤mass R C sign P' Q' := by
  apply Finset.sum_le_sum
  intro i _
  have mono (a : Bool) : weight R C sign P Q i a≤weight R C sign P' Q' i a :=
    Nat.mul_le_mul (Finset.card_le_card (Finset.filter_subset_filter _ hP))
      (Finset.card_le_card (Finset.filter_subset_filter _ hQ))
  exact min_le_min (mono false) (mono true)

/-- Root normalized mass is at least n/8 for all per-coordinate signs,
including the signs for the output and their simultaneous reversal. -/
theorem root (n : ℕ) (sign : BasisIndex n→Bool) :
    n*(Fintype.card (Row n)*Fintype.card (SlimCol n)) ≤
      8*mass (row n) (col n) sign Finset.univ Finset.univ := by
  have h : n≤2^n := (Nat.lt_two_pow_self (n:=n)).le
  have r : Fintype.card (Row n)≤2*(stringRows n).card := by
    simp only [Row,stringRows,Fintype.card_sum,Fintype.card_finset,Fintype.card_fin,
      Finset.card_map,Finset.card_univ]
    omega
  have c : Fintype.card (SlimCol n)≤2*(stringCols n).card := by
    simp only [SlimCol,stringCols,Fintype.card_sum,Fintype.card_finset,Fintype.card_fin,
      Finset.card_map,Finset.card_univ]
    omega
  calc
    _ ≤ n*((2*(stringRows n).card)*(2*(stringCols n).card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul r c)
    _ = 4*(n*((stringRows n).card*(stringCols n).card)) := by ring
    _ = 8*mass (row n) (col n) sign (stringRows n) (stringCols n) := by rw [← strings]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (mass_mono _ _ _ (Finset.subset_univ _) (Finset.subset_univ _))

/-- No factorization through rank-one terms can use fewer coordinates
than the displayed signed presentation. -/
theorem minimal (K : Type*) [Field K] {T : Type*} [Fintype T] (n : ℕ)
    (U : Matrix (Row n) T K) (V : Matrix T (SlimCol n) K) (eqn : slim K n=U*V) :
    Fintype.card (BasisIndex n)≤Fintype.card T := by
  simpa [BasisIndex,I,two_mul] using slim_factor_lower n U V eqn

/-- A positive binary presentation has mass at most its area on every
rectangle, since choosing the true literals pays for the one entries. -/
theorem positive_mass {X Y I : Type*} [Fintype I] (R : I→X→Bool) (C : I→Y→Bool)
    (unit : ∀ x y,value R C (fun _ ↦ false) x y≤1) (P : Finset X) (Q : Finset Y) :
    mass R C (fun _ ↦ false) P Q≤P.card*Q.card := by
  have total : (∑ x∈P,∑ y∈Q,value R C (fun _ ↦ false) x y) =
      ∑ i,((P.filter (fun x ↦ R i x=true)).card:ℤ)*((Q.filter (fun y ↦ C i y=true)).card:ℤ) := by
    simp only [value,Bool.false_eq_true,if_false,one_mul]
    calc
      _ = ∑ x∈P,∑ i,∑ y∈Q,flag (R i x)*flag (C i y) :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = ∑ i,∑ x∈P,∑ y∈Q,flag (R i x)*flag (C i y) := Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum,← Finset.sum_mul,flag,Finset.sum_boole]
  have cap : (∑ x∈P,∑ y∈Q,value R C (fun _ ↦ false) x y)≤(P.card:ℤ)*Q.card := by
    calc
      _ ≤ ∑ _x∈P,∑ _y∈Q,(1:ℤ) := Finset.sum_le_sum (fun x _ ↦ Finset.sum_le_sum (fun y _ ↦ unit x y))
      _ = _ := by simp
  rw [total] at cap
  apply (Finset.sum_le_sum (fun i (_ : i∈univ) ↦ min_le_right (weight R C (fun _ ↦ false) P Q i false)
    (weight R C (fun _ ↦ false) P Q i true))).trans
  dsimp only [weight,colBit]
  exact_mod_cast cap

def cleanRow (n : ℕ) (i : BasisIndex n) (x : Row n) := decide (cleanLeft ℤ n x i=1)
def cleanCol (n : ℕ) (i : BasisIndex n) (y : SlimCol n) := decide (cleanRight ℤ n i y=1)

/-- The very same matrix has another minimum, positive representation. -/
theorem clean_value (n : ℕ) (x : Row n) (y : SlimCol n) :
    value (cleanRow n) (cleanCol n) (fun _ ↦ false) x y=slim ℤ n x y := by
  have left (i : BasisIndex n) : flag (cleanRow n i x)=cleanLeft ℤ n x i := by
    cases x <;> cases i <;> simp [cleanRow,flag,cleanLeft,bit]
  have right (i : BasisIndex n) : flag (cleanCol n i y)=cleanRight ℤ n i y := by
    cases i <;> cases y <;> simp [cleanCol,flag,cleanRight,bit]
  simp only [value,Bool.false_eq_true,if_false,one_mul,left,right,slim_clean_factor,Matrix.mul_apply]

theorem clean_score (n : ℕ) (P : Finset (Row n)) (Q : Finset (SlimCol n)) :
    mass (cleanRow n) (cleanCol n) (fun _ ↦ false) P Q ≤ P.card*Q.card := by
  apply positive_mass
  intro x y
  rw [clean_value]
  rcases boolean_family n x (includeCol y) with h|h
  · change family ℤ n x (includeCol y)≤1
    omega
  · change family ℤ n x (includeCol y)≤1
    omega

end LogRank.SignedPivotOptimalBarrier
