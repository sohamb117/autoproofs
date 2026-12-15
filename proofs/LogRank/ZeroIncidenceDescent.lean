import proofs.LogRank.ApproximateBlockCorners
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A low-rank zero pattern with at least half zeros in every row has
a large zero rectangle over any field. Keep a quarter of the rows by
zeroing a previously nonzero column until a quarter of all columns are
identically zero. Each such step strictly decreases row-space dimension. -/

namespace LogRank.ZeroIncidenceDescent

open Finset Matrix Submodule

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [DecidableEq K]

noncomputable def rowRank (M : Matrix X Y K) (P : Finset X) :=
  (M.submatrix (Subtype.val : P→X) id).rank

omit [DecidableEq K] in
theorem drop (M : Matrix X Y K) (P U : Finset X) (sub : U⊆P) (j : Y)
    (allZero : ∀ x∈U,M x j=0) (live : ∃ x∈P,M x j≠0) : rowRank M U<rowRank M P := by
  let A := M.submatrix (Subtype.val : U→X) id
  let C := M.submatrix (Subtype.val : P→X) id
  change A.rank<C.rank
  rw [A.rank_eq_finrank_span_row,C.rank_eq_finrank_span_row]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono ?_) ?_
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,sub x.property⟩,rfl⟩
  · intro eqn
    obtain ⟨x,hx,hit⟩ := live
    let V : Submodule K (Y→K) := LinearMap.ker (LinearMap.proj (R:=K) (φ:=fun _ : Y ↦ K) j)
    have inc : span K (Set.range A.row)≤V := by
      apply span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact allZero _ u.property
    have mem : C.row ⟨x,hx⟩ ∈ span K (Set.range C.row) := subset_span ⟨_,rfl⟩
    rw [←eqn] at mem
    exact hit (inc mem)

noncomputable def zeros (M : Matrix X Y K) (P : Finset X) : Finset Y := by
  classical
  exact univ.filter (fun y ↦ ∀ x∈P,M x y=0)

theorem mem_zeros (M : Matrix X Y K) (P : Finset X) (y : Y) :
    y∈zeros M P ↔ ∀ x∈P,M x y=0 := by
  classical
  simp [zeros]

private theorem step (M : Matrix X Y K) (P : Finset X)
    (half : ∀ x,Fintype.card Y≤2*(univ.filter (fun y ↦ M x y=0)).card)
    (few : ¬Fintype.card Y≤4*(zeros M P).card) :
    ∃ j : Y,(∃ x∈P,M x j≠0) ∧ P.card≤4*(P.filter (fun x ↦ M x j=0)).card := by
  classical
  let A := zeros M P
  let S := univ \ A
  let active (y : Y) := P.filter (fun x ↦ M x y=0)
  have small : 4*A.card<Fintype.card Y := Nat.lt_of_not_ge few
  have pop : 0<Fintype.card Y := by omega
  have many : S.Nonempty := by
    have h := card_sdiff_add_card_eq_card (s:=A) (t:=univ) (subset_univ _)
    change S.card+A.card=univ.card at h
    rw [card_univ] at h
    exact card_pos.mp (by omega)
  obtain ⟨j,hj,maximal⟩ := S.exists_max_image (fun y ↦ (active y).card) many
  have rows (x : X) : Fintype.card Y≤4*(S.filter (fun y ↦ M x y=0)).card := by
    let Z := univ.filter (fun y ↦ M x y=0)
    have h := card_sdiff_add_card_inter Z A
    have le := card_le_card (inter_subset_right (s₁:=Z) (s₂:=A))
    have e : Z \ A=S.filter (fun y ↦ M x y=0) := by ext y; simp [Z,S,and_comm]
    have big := half x
    change Fintype.card Y≤2*Z.card at big
    rw [e] at h
    omega
  have exchange : (∑ x∈P,(S.filter (fun y ↦ M x y=0)).card)=∑ y∈S,(active y).card := by
    calc
      _ = ∑ x∈P,∑ y∈S,if M x y=0 then (1:ℕ) else 0 := sum_congr rfl (fun x _ ↦
        (sum_boole (α:=ℕ) (fun y ↦ M x y=0) S).symm)
      _ = ∑ y∈S,∑ x∈P,if M x y=0 then (1:ℕ) else 0 := sum_comm
      _ = _ := sum_congr rfl (fun y _ ↦ sum_boole (α:=ℕ) (fun x ↦ M x y=0) P)
  have count : P.card*Fintype.card Y≤(4*(active j).card)*Fintype.card Y := calc
    _ = ∑ _x∈P,Fintype.card Y := by simp
    _ ≤ ∑ x∈P,4*(S.filter (fun y ↦ M x y=0)).card := sum_le_sum (fun x _ ↦ rows x)
    _ = 4*∑ y∈S,(active y).card := by rw [←mul_sum,exchange]
    _ ≤ 4*∑ _y∈S,(active j).card := Nat.mul_le_mul_left _ (sum_le_sum maximal)
    _ = (4*(active j).card)*S.card := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_univ S)
  refine ⟨j,?_,Nat.le_of_mul_le_mul_right count pop⟩
  have outside := (mem_sdiff.mp hj).2
  have no : ¬∀ x∈P,M x j=0 := fun all ↦ outside ((mem_zeros M P j).mpr all)
  push_neg at no
  exact no

theorem rectangle (M : Matrix X Y K)
    (half : ∀ x,Fintype.card Y≤2*(univ.filter (fun y ↦ M x y=0)).card) (k : ℕ) (rank : M.rank≤k) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤4^k*L.card ∧ Fintype.card Y≤4*Q.card ∧
      ∀ x∈L,∀ y∈Q,M x y=0 := by
  classical
  have loop (n : ℕ) (P : Finset X) (low : rowRank M P≤n) :
      ∃ L : Finset X,∃ Q : Finset Y,P.card≤4^n*L.card ∧ Fintype.card Y≤4*Q.card ∧
        ∀ x∈L,∀ y∈Q,M x y=0 := by
    induction n generalizing P with
    | zero =>
      let Q := zeros M P
      have done : Fintype.card Y≤4*Q.card := by
        by_contra bad
        obtain ⟨j,live,_⟩ := step M P half bad
        have lt := drop M P (P.filter (fun x ↦ M x j=0)) (filter_subset ..) j
          (fun _ hx ↦ (mem_filter.mp hx).2) live
        omega
      exact ⟨P,Q,by simp,done,fun x hx y hy ↦ (mem_zeros M P y).mp hy x hx⟩
    | succ n ih =>
      let Q := zeros M P
      by_cases done : Fintype.card Y≤4*Q.card
      · exact ⟨P,Q,Nat.le_mul_of_pos_left _ (by positivity),done,fun x hx y hy ↦ (mem_zeros M P y).mp hy x hx⟩
      · obtain ⟨j,live,keep⟩ := step M P half done
        let U := P.filter (fun x ↦ M x j=0)
        have lt := drop M P U (filter_subset ..) j (fun _ hx ↦ (mem_filter.mp hx).2) live
        obtain ⟨L,S,hL,hS,zero⟩ := ih U (by omega)
        exact ⟨L,S,keep.trans ((Nat.mul_le_mul_left 4 hL).trans_eq (by rw [pow_succ]; ring)),hS,zero⟩
  have bound : rowRank M univ≤k := (IntegerRankReduction.submatrix_le M (Subtype.val : ↥(univ:Finset X)→X) id).trans rank
  simpa using loop k univ bound

end LogRank.ZeroIncidenceDescent
