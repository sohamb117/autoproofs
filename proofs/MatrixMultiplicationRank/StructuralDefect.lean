import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import proofs.MatrixMultiplicationRank.PencilRank

namespace TensorDefect
open Matrix LinearMap Module

variable {F I T : Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
abbrev M (I F : Type*) := Matrix I I F
abbrev Cube (I : Type*) := I × (I × I)

def Formula (A B C : T → M I F) : Prop :=
  ∀ x y p q r s, (∑ t, A t x y * B t p q * C t r s) =
    if y = p ∧ q = r ∧ s = x then 1 else 0

def U (C : T → M I F) : Matrix (I × T) (Cube I) F :=
  fun xt k => if xt.1 = k.1 then C xt.2 k.2.2 k.2.1 else 0

def V (B : T → M I F) : Matrix (Cube I) (I × T) F :=
  fun k yt => if k.2.1 = yt.1 then B yt.2 k.1 k.2.2 else 0

def D (A : T → M I F) := Matrix.blockDiagonal A

theorem DU_apply (A C : T → M I F) (x : I) (t : T) (p q μ : I) :
    (D A * U C) (x,t) (p,q,μ) = A t x p * C t μ q := by
  classical
  simp [D,U, Matrix.mul_apply, Matrix.blockDiagonal_apply,Fintype.sum_prod_type,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem split_identity (A B C : T → M I F) (h : Formula A B C) :
    V B * (D A * U C) = 1 := by
  classical
  ext ⟨p,q,μ⟩ ⟨p',q',μ'⟩
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, V, DU_apply, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  change (∑ t, B t p μ * (A t q p' * C t μ' q')) = _
  calc
    _ = ∑ t, A t q p' * B t p μ * C t μ' q' := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [h]
      by_cases hp : p'=p <;> by_cases hq : q'=q <;> by_cases hm : μ=μ' <;>
        simp_all [Matrix.one_apply,Prod.mk.injEq,eq_comm]

omit [Fintype T] [DecidableEq T] in
theorem UV_apply (B C : T → M I F) (x y : I) (i j : T) :
    (U C * V B) (x,i) (y,j) = (B j * C i) x y := by
  classical
  simp [U,V, Matrix.mul_apply,Fintype.sum_prod_type, ite_mul,mul_ite,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

omit [DecidableEq I] in
theorem block_entry (A : T → M I F) (H : Matrix (I×T) (I×T) F) (x y : I) (i j : T) :
    (D A * H * D A) (x,i) (y,j) =
      ((A i) * (H.submatrix (fun p => (p,i)) (fun q => (q,j))) * A j) x y := by
  classical
  simp [D, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,Fintype.sum_prod_type,
    ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']

def defect (A B C : T → M I F) : Matrix (I×T) (I×T) F :=
  D A - D A * (U C * V B) * D A

theorem defect_apply (A B C : T → M I F) (x y : I) (i j : T) :
    defect A B C (x,i) (y,j) =
      (if i=j then A i x y else 0) - (A i * (B j * C i) * A j) x y := by
  have hs : (U C * V B).submatrix (fun p => (p,i)) (fun q => (q,j)) = B j * C i := by
    ext p q
    exact UV_apply B C p q i j
  rw [defect, Matrix.sub_apply, block_entry, hs]
  rfl

theorem rank_sub_split {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Z : Matrix m m F) (L : Matrix m n F) (R : Matrix n m F)
    (h : R * (Z*L) = 1) :
    (Z-Z*(L*R)*Z).rank + Fintype.card n = Z.rank := by
  classical
  let f := Z.mulVecLin
  let g := (Z*L).mulVecLin
  let p := R.mulVecLin
  have pg (x) : p (g x) = x := by
    change R.mulVecLin ((Z*L).mulVecLin x) = x
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_one]
    rfl
  let k := (Z-Z*(L*R)*Z).mulVecLin
  have ke (x) : k x = f x - g (p (f x)) := by
    change (Z-Z*(L*R)*Z).mulVecLin x = _
    simp [f,g,p,Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have sub : LinearMap.range k ⊔ LinearMap.range g = LinearMap.range f := by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨x,rfl⟩
        refine ⟨x-L.mulVecLin (p (f x)),?_⟩
        simp [ke,f,g, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      · rintro _ ⟨x,rfl⟩
        exact ⟨L.mulVecLin x,by simp [f,g, Matrix.mulVecLin_mul]⟩
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨k x,⟨x,rfl⟩,g (p (f x)),⟨_,rfl⟩,by simp [ke]⟩
  have ds : Disjoint (LinearMap.range k) (LinearMap.range g) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨a,ha⟩ ⟨b,hb⟩
    have pa : p x = 0 := by rw [← ha,ke,map_sub,pg,sub_self]
    have pb : b=0 := by rw [← hb,pg] at pa; exact pa
    rw [← hb,pb,map_zero]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range k) (LinearMap.range g)
  rw [sub,ds.eq_bot,finrank_bot,add_zero] at dim
  have gr : (Z*L).rank = Fintype.card n := by
    apply le_antisymm (Matrix.rank_le_card_width _)
    have le := Matrix.rank_mul_le_right R (Z*L)
    simpa [h] using le
  change finrank F (LinearMap.range k) + _ = finrank F (LinearMap.range f)
  rw [← gr]
  exact dim.symm

omit [DecidableEq I] in
theorem block_mulVec (A : T → M I F) (v : I×T → F) (x : I) (t : T) :
    (D A).mulVecLin v (x,t) = (A t).mulVecLin (fun y => v (y,t)) x := by
  classical
  simp [D,Matrix.mulVecLin_apply, Matrix.mulVec,dotProduct, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq]

omit [DecidableEq I] in
theorem rank_block (A : T → M I F) : (D A).rank = ∑ t, (A t).rank := by
  classical
  let E : LinearMap.range (D A).mulVecLin →ₗ[F] (∀ t, LinearMap.range (A t).mulVecLin) :=
    { toFun := fun v t => ⟨fun i => v.1 (i,t),by
        obtain ⟨w,hw⟩ := v.2
        exact ⟨fun i => w (i,t),by funext i; rw [← hw,block_mulVec]⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Bijective E := by
    constructor
    · intro a b hab
      apply Subtype.ext
      funext ⟨i,t⟩
      exact congrArg (fun z : ∀ t, LinearMap.range (A t).mulVecLin => (z t).1 i) hab
    · intro v
      choose w hw using fun t => (v t).2
      refine ⟨⟨(D A).mulVecLin (fun k => w k.2 k.1), _,rfl⟩,?_⟩
      funext t
      apply Subtype.ext
      funext i
      exact (block_mulVec _ _ _ _).trans (congrFun (hw t) i)
  have hf := (LinearEquiv.ofBijective E he).finrank_eq
  rw [Module.finrank_pi_fintype] at hf
  exact hf

theorem defect_rank (A B C : T → M I F) (h : Formula A B C) :
    (defect A B C).rank + (Fintype.card I)^3 = ∑ t, (A t).rank := by
  have z := rank_sub_split (D A) (U C) (V B) (split_identity A B C h)
  rw [rank_block] at z
  simpa [defect,Cube,pow_succ,Nat.mul_assoc] using z

theorem matrix_zero_of_rank_zero {n : Type*} [Fintype n] (X : Matrix n n F)
    (hz : X.rank=0) : X=0 := by
  classical
  have hr : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hz
  have hf : X.mulVecLin = 0 := LinearMap.range_eq_bot.mp hr
  apply Matrix.toLin'.injective
  simpa only [Matrix.toLin'_apply',map_zero] using hf

theorem saturated_products (A B C : T → M I F) (h : Formula A B C)
    (tight : (∑ t, (A t).rank) = (Fintype.card I)^3) (i j : T) :
    A i * (B j * C i) * A j = if i=j then A i else 0 := by
  have rk := defect_rank A B C h
  rw [tight] at rk
  have hz := matrix_zero_of_rank_zero (defect A B C) (by omega)
  ext x y
  have entry := congrArg (fun X : Matrix (I×T) (I×T) F => X (x,i) (y,j)) hz
  change defect A B C (x,i) (y,j) = 0 at entry
  rw [defect_apply] at entry
  by_cases eq : i=j <;> simpa [eq,sub_eq_zero,eq_comm] using entry

theorem saturated_domination (A B C : T → M I F) (h : Formula A B C)
    (tight : (∑ t, (A t).rank) = (Fintype.card I)^3) (j : T) :
    (A j).rank ≤ (B j).rank ∧ (A j).rank ≤ (C j).rank := by
  have eq := saturated_products A B C h tight j j
  simp only [if_pos rfl] at eq
  have bounded := (Matrix.rank_mul_le_left (A j*(B j*C j)) (A j)).trans
      (Matrix.rank_mul_le_right (A j) (B j * C j))
  rw [eq] at bounded
  exact ⟨bounded.trans (Matrix.rank_mul_le_left _ _),bounded.trans (Matrix.rank_mul_le_right _ _)⟩

theorem other_ranks (A B C : T → M I F) (h : Formula A B C)
    (tight : (∑ t, (A t).rank) = (Fintype.card I)^3) (i j : T) (ne : i≠j)
    (full : (A i).rank = Fintype.card I) : 2*(A j).rank ≤ Fintype.card I := by
  have hi := saturated_domination A B C h tight i
  have hj := saturated_domination A B C h tight j
  have z := saturated_products A B C h tight i j
  rw [if_neg ne] at z
  have z' : A i * (B j * (C i * A j))=0 := by simpa [Matrix.mul_assoc] using z
  have h₁ := Matrix.rank_add_rank_le_card_of_mul_eq_zero z'
  have h₂ := PencilRank.sylvester (B j) (C i * A j)
  have h₃ := PencilRank.sylvester (C i) (A j)
  omega

theorem at_least_twenty_five (A B C : T → M (Fin 3) F) (h : Formula A B C)
    (tight : (∑ t, (A t).rank) = 27) (i : T) (full : (A i).rank = 3) :
    25 ≤ Fintype.card T := by
  have tight' : (∑ t, (A t).rank) = (Fintype.card (Fin 3))^3 := by simpa using tight
  have cap (t : T) : (A t).rank ≤ (if t=i then 2 else 0)+1 := by
    by_cases e : t=i
    · subst t; simp [full]
    · have hi := other_ranks A B C h tight' i t (Ne.symm e) (by simpa using full)
      simp only [Fintype.card_fin] at hi
      simp [e]
      omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => cap t)
  simp [Finset.sum_add_distrib, tight] at total
  omega

noncomputable def rankCount (A : Fin 22 → M (Fin 3) F) (n : Nat) : Nat := by
  classical
  exact (Finset.univ.filter (fun t => (A t).rank=n)).card

theorem saturated_signature (A B C : Fin 22 → M (Fin 3) F) (h : Formula A B C)
    (tight : (∑ t, (A t).rank) = 27) (nz : ∀ t, A t≠0) :
    rankCount A 2 = 5 ∧ rankCount A 1 = 17 := by
  classical
  have ranks (t : Fin 22) : (A t).rank=1 ∨ (A t).rank=2 := by
    have upper := Matrix.rank_le_card_width (A t)
    simp only [Fintype.card_fin] at upper
    by_contra miss
    have pos : (A t).rank ≠ 0 := fun hz => nz t (matrix_zero_of_rank_zero _ hz)
    have three : (A t).rank=3 := by omega
    have bad := at_least_twenty_five A B C h tight t three
    norm_num at bad
  have one (t : Fin 22) : (if (A t).rank=1 then 1 else 0) +
      (if (A t).rank=2 then 1 else 0) = 1 := by
    rcases ranks t with h|h <;> simp [h]
  have weight (t : Fin 22) : (A t).rank = 1 + (if (A t).rank=2 then 1 else 0) := by
    rcases ranks t with h|h <;> simp [h]
  have counts := Finset.sum_congr (show (Finset.univ : Finset (Fin 22))=Finset.univ from rfl) (fun t _ => one t)
  have wt := Finset.sum_congr (show (Finset.univ : Finset (Fin 22))=Finset.univ from rfl) (fun t _ => weight t)
  simp [Finset.sum_add_distrib, tight] at counts wt
  unfold rankCount
  omega

omit [DecidableEq T] [Fintype I] in
theorem cyclic (A B C : T → M I F) (h : Formula A B C) : Formula B C A := by
  intro x y p q r s
  calc
    _ = ∑ t, A t r s * B t x y * C t p q := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [h]; simp [and_comm,and_assoc,and_left_comm]

#print axioms defect_rank
#print axioms saturated_products
#print axioms at_least_twenty_five
#print axioms saturated_signature
end TensorDefect
