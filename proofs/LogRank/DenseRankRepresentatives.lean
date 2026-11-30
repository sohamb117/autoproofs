import proofs.LogRank.ProfileProtocol
import proofs.LogRank.IntegerRankReduction

/-! One actual representative per binary row and column. Both owners can
replace their inputs locally, and every restriction of the resulting table
is a restriction of the original matrix. -/

namespace LogRank.DenseRankRepresentatives

open Matrix

private theorem representatives {U V : Type*} [Fintype U] (f : U → V) :
    ∃ P : Finset U, ∃ send : U → P, Function.Injective (fun a : P ↦ f a.val) ∧
      ∀ x, f (send x).val = f x := by
  classical
  let S := Finset.univ.image f
  let pick (s : S) := (Finset.mem_image.mp s.property).choose
  have picked (s : S) : f (pick s)=s.val := (Finset.mem_image.mp s.property).choose_spec.2
  let P := Finset.univ.image pick
  let key (x : U) : S := ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  let send (x : U) : P := ⟨pick (key x),Finset.mem_image_of_mem pick (Finset.mem_univ _)⟩
  refine ⟨P,send,?_,fun x ↦ picked (key x)⟩
  intro x y eqn
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp x.property
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp y.property
  have same : a=b := Subtype.ext ((picked a).symm.trans
    ((congrArg f ha).trans (eqn.trans ((congrArg f hb).symm.trans (picked b)))))
  exact Subtype.ext (ha.symm.trans ((congrArg pick same).trans hb))

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem row_representatives (K : Type*) [Field K] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    ∃ P : Finset X, ∃ row : X → P, P.card ≤ 2^(M.map (Int.castRingHom K)).rank ∧
      ∀ x y,M (row x).val y=M x y := by
  classical
  let N := M.map (Int.castRingHom K)
  obtain ⟨P,row,inj,same⟩ := representatives N.row
  let A := N.submatrix (Subtype.val : P → X) id
  have bin (x : P) (y : Y) : A x y=0 ∨ A x y=1 := by
    change (M x.val y : K)=0 ∨ (M x.val y : K)=1
    rcases binary x.val y with e|e <;> simp [e]
  have count : P.card ≤ 2^A.rank := by
    simpa only [Fintype.card_coe] using ProfileProtocol.card_rows (A:=A) bin inj
  have rank : A.rank ≤ N.rank := IntegerRankReduction.submatrix_le N Subtype.val id
  refine ⟨P,row,count.trans (Nat.pow_le_pow_right (by decide) rank),?_⟩
  intro x y
  have eqn := congrFun (same x) y
  change (M (row x).val y : K)=(M x y : K) at eqn
  rcases binary (row x).val y with hp|hp <;> rcases binary x y with hq|hq <;> simp_all

/-- The bit table is preserved on the nose under the two local maps. Its
representative domain has area at most four to its rank over any field. -/
theorem choose (K : Type*) [Field K] (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    ∃ P : Finset X, ∃ Q : Finset Y, ∃ row : X → P, ∃ col : Y → Q,
      P.card*Q.card ≤ 2^(2*(M.map (Int.castRingHom K)).rank) ∧
      ∀ x y,M (row x).val (col y).val=M x y := by
  obtain ⟨P,row,rows,hr⟩ := row_representatives K M binary
  obtain ⟨Q,col,cols,hc⟩ := row_representatives K M.transpose (fun y x ↦ binary x y)
  let r := (M.map (Int.castRingHom K)).rank
  change Q.card ≤ 2^(M.map (Int.castRingHom K)).transpose.rank at cols
  rw [Matrix.rank_transpose] at cols
  refine ⟨P,Q,row,col,?_,fun x y ↦ (hr x _).trans (hc y x)⟩
  calc P.card*Q.card ≤ 2^r*2^r := Nat.mul_le_mul rows cols
       _ = 2^(2*r) := by rw [← pow_add,two_mul]

end LogRank.DenseRankRepresentatives
