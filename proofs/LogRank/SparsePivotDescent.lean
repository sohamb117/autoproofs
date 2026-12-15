import proofs.LogRank.ZeroIncidenceDescent
import proofs.LogRank.SparseBasisZeroCorner

/-! Sparse support guarantees a large zero rectangle over every field.
Use one live pivot column at a time. As long as at least half the
columns are live, a pivot costs at most twice the row sparsity and its
zero set strictly decreases rank. -/

namespace LogRank.SparsePivotDescent

open Matrix Finset ZeroIncidenceDescent

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [DecidableEq K]

def degree (M : Matrix X Y K) (x : X) := (univ.filter (fun y ↦ M x y≠0)).card

private theorem pivot (M : Matrix X Y K) (P : Finset X) (a d : ℕ)
    (thin : ∀ x∈P,d*degree M x≤a*Fintype.card Y)
    (few : ¬Fintype.card Y≤2*(zeros M P).card) :
    ∃ j : Y,(∃ x∈P,M x j≠0) ∧ (d-2*a)*P.card≤d*(P.filter (fun x ↦ M x j=0)).card := by
  classical
  let A := zeros M P
  let S := univ \ A
  let supp (y : Y) := P.filter (fun x ↦ M x y≠0)
  have parts : S.card+A.card=Fintype.card Y := (card_sdiff_add_card_eq_card (subset_univ A)).trans card_univ
  have more : 2*A.card<Fintype.card Y := Nat.lt_of_not_ge few
  have pop : 0<S.card := by omega
  have many : Fintype.card Y≤2*S.card := by omega
  obtain ⟨j,hj,least⟩ := S.exists_min_image (fun y ↦ (supp y).card) (card_pos.mp pop)
  have exchange : (∑ y∈S,(supp y).card)=∑ x∈P,(S.filter (fun y ↦ M x y≠0)).card := by
    calc
      _ = ∑ y∈S,∑ x∈P,if M x y≠0 then (1:ℕ) else 0 := sum_congr rfl (fun y _ ↦
        (sum_boole (α:=ℕ) (fun x ↦ M x y≠0) P).symm)
      _ = ∑ x∈P,∑ y∈S,if M x y≠0 then (1:ℕ) else 0 := sum_comm
      _ = _ := sum_congr rfl (fun x _ ↦ sum_boole (α:=ℕ) (fun y ↦ M x y≠0) S)
  have count : d*(supp j).card*S.card≤(2*a*P.card)*S.card := calc
    _ = d*∑ _y∈S,(supp j).card := by simp; ring
    _ ≤ d*∑ y∈S,(supp y).card := Nat.mul_le_mul_left _ (sum_le_sum least)
    _ = ∑ x∈P,d*(S.filter (fun y ↦ M x y≠0)).card := by rw [exchange,mul_sum]
    _ ≤ ∑ x∈P,a*Fintype.card Y := sum_le_sum (fun x hx ↦ (Nat.mul_le_mul_left _ (card_le_card
      (show S.filter (fun y ↦ M x y≠0)⊆univ.filter (fun y ↦ M x y≠0) from
        filter_subset_filter _ (subset_univ S)))).trans (thin x hx))
    _ = (a*P.card)*Fintype.card Y := by simp; ring
    _ ≤ (a*P.card)*(2*S.card) := Nat.mul_le_mul_left _ many
    _ = _ := by ring
  have low := Nat.le_of_mul_le_mul_right count pop
  have partition : (P.filter (fun x ↦ M x j=0)).card+(supp j).card=P.card :=
    filter_card_add_filter_neg_card_eq_card (s:=P) (fun x ↦ M x j=0)
  have times := congrArg (d*·) partition
  simp only [Nat.mul_add] at times
  have no : ¬∀ x∈P,M x j=0 := fun all ↦ (mem_sdiff.mp hj).2 ((mem_zeros M P j).mpr all)
  push_neg at no
  exact ⟨j,no,by rw [Nat.sub_mul]; omega⟩

/-- A separate sparsity bound on each original row is inherited for
every current row, because the pivot never discards columns. -/
theorem rowwise (M : Matrix X Y K) (P : Finset X) (a d r : ℕ)
    (thin : ∀ x∈P,d*degree M x≤a*Fintype.card Y) (rank : rowRank M P≤r) :
    ∃ L : Finset X,∃ Q : Finset Y,(d-2*a)^r*P.card≤d^r*L.card ∧ Fintype.card Y≤2*Q.card ∧
      ∀ x∈L,∀ y∈Q,M x y=0 := by
  classical
  induction r generalizing P with
  | zero =>
    let Q := zeros M P
    have done : Fintype.card Y≤2*Q.card := by
      by_contra bad
      obtain ⟨j,live,_⟩ := pivot M P a d thin bad
      have decrease := drop M P (P.filter (fun x ↦ M x j=0)) (filter_subset ..) j
        (fun _ hx ↦ (mem_filter.mp hx).2) live
      omega
    exact ⟨P,Q,by simp,done,fun x hx y hy ↦ (mem_zeros M P y).mp hy x hx⟩
  | succ r ih =>
    let Q := zeros M P
    by_cases done : Fintype.card Y≤2*Q.card
    · exact ⟨P,Q,Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le ..) _),done,
        fun x hx y hy ↦ (mem_zeros M P y).mp hy x hx⟩
    · obtain ⟨j,live,keep⟩ := pivot M P a d thin done
      let U := P.filter (fun x ↦ M x j=0)
      have decrease := drop M P U (filter_subset ..) j (fun _ hx ↦ (mem_filter.mp hx).2) live
      obtain ⟨L,S,rows,cols,zero⟩ := ih U (fun x hx ↦ thin x (mem_filter.mp hx).1) (by omega)
      refine ⟨L,S,?_,cols,zero⟩
      calc
        _ = (d-2*a)^r*((d-2*a)*P.card) := by rw [pow_succ]; ring
        _ ≤ (d-2*a)^r*(d*U.card) := Nat.mul_le_mul_left _ keep
        _ = d*((d-2*a)^r*U.card) := by ring
        _ ≤ d*(d^r*L.card) := Nat.mul_le_mul_left _ rows
        _ = _ := by rw [pow_succ]; ring

/-- With nonzero density at most a/d, some half of the columns are all
zero on a row fraction at least (1−4a/d)^r / 2 when 4a≤d. -/
theorem corner (M : Matrix X Y K) (a d r : ℕ)
    (density : d*(∑ x,degree M x)≤a*(Fintype.card X*Fintype.card Y)) (rank : M.rank≤r) :
    ∃ L : Finset X,∃ Q : Finset Y,(d-4*a)^r*Fintype.card X≤2*d^r*L.card ∧ Fintype.card Y≤2*Q.card ∧
      ∀ x∈L,∀ y∈Q,M x y=0 := by
  classical
  let H := univ.filter (fun x ↦ d*degree M x≤2*a*Fintype.card Y)
  have first : Fintype.card X≤2*H.card := by
    apply SparseBasisZeroCorner.half_nat (fun x ↦ d*degree M x) (2*a*Fintype.card Y)
    rw [←mul_sum]
    exact (Nat.mul_le_mul_left 2 density).trans_eq (by ring)
  have ranks : rowRank M H≤r := (IntegerRankReduction.submatrix_le M (Subtype.val : H→X) id).trans rank
  obtain ⟨L,Q,rows,cols,zero⟩ := rowwise M H (2*a) d r (fun x hx ↦ (mem_filter.mp hx).2) ranks
  rw [show 2*(2*a)=4*a by ring] at rows
  refine ⟨L,Q,?_,cols,zero⟩
  calc
    _ ≤ (d-4*a)^r*(2*H.card) := Nat.mul_le_mul_left _ first
    _ = 2*((d-4*a)^r*H.card) := by ring
    _ ≤ 2*(d^r*L.card) := Nat.mul_le_mul_left _ rows
    _ = _ := by ring

end LogRank.SparsePivotDescent
