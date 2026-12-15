import proofs.LogRank.BilinearSignDimension
import proofs.LogRank.BooleanMomentSpace

/-! Normalizing each sign column at one row embeds its direction in the
Boolean cube. Linear and quadratic Boolean observations are controlled by
the ordinary sign rank and the row-pair product rank. -/

namespace LogRank.NormalizedSignMoments

open Finset Matrix Submodule BooleanMomentSpace BilinearSignDimension

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
private theorem signs_of_sq {a : ℝ} (sq : a^2=1) : a=1 ∨ a= -1 := by
  have h : (a-1)*(a+1)=0 := by nlinarith
  rcases mul_eq_zero.mp h with eqn|eqn <;> [left;right] <;> linarith

def profile (v : X→ℝ) (x₀ : X) : Finset X := by
  classical
  exact univ.filter (fun x ↦ v x₀*v x=(-1:ℝ))

def points (S : Matrix X Y ℝ) (x₀ : X) (y : Y) : Finset X := profile (S.col y) x₀

omit [Fintype Y] in
private theorem one_var (S : Matrix X Y ℝ) (x₀ x : X) (y : Y) (signs : ∀ i j,(S i j)^2=1) :
    mono (points S x₀) {x} y=(1-S x₀ y*S x y)/2 := by
  classical
  rcases signs_of_sq (signs x₀ y) with h|h <;> rcases signs_of_sq (signs x y) with g|g <;>
    norm_num [mono,points,profile,Matrix.col_apply,h,g]

omit [Fintype X] [Fintype Y] in
private def scale (a : Y→ℝ) : (Y→ℝ) →ₗ[ℝ] (Y→ℝ) where
  toFun v := a*v
  map_add' _ _ := mul_add ..
  map_smul' _ _ := mul_smul_comm ..

/-- The degree-one Boolean observations retain at least the sign rank. -/
theorem first_rank (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1) :
    S.rank≤Module.finrank ℝ (degreeSpace (points S x₀) 1) := by
  classical
  let D := degreeSpace (points S x₀) 1
  let u := scale (S.row x₀)
  have one : (1 : Y→ℝ)∈D := by simpa using mem (points S x₀) ∅ 1 (by simp)
  have inside : span ℝ (Set.range S.row)≤D.map u := by
    apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    let bit := mono (points S x₀) {x}
    refine ⟨1-(2:ℝ) • bit,D.sub_mem one (D.smul_mem _ (mem _ _ _ (by simp))),?_⟩
    funext y
    change S x₀ y*(1-2*mono (points S x₀) {x} y)=S x y
    rw [one_var S x₀ x y signs]
    calc S x₀ y * (1 - 2*((1-S x₀ y*S x y)/2)) = (S x₀ y)^2*S x y := by ring
         _ = _ := by rw [signs,one_mul]
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono inside).trans (Submodule.finrank_map_le _ _)

/-- The linear dimension of the normalized Boolean points is exactly the
sign rank. The fixed anchor provides the constant affine coordinate. -/
theorem degree_one (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1) :
    Module.finrank ℝ (degreeSpace (points S x₀) 1)=S.rank := by
  classical
  apply le_antisymm _ (first_rank S x₀ signs)
  let W := span ℝ (Set.range S.row)
  let V := W.map (scale (S.row x₀))
  have row (x : X) : (S.row x₀)*(S.row x)∈V := ⟨S.row x,subset_span ⟨x,rfl⟩,rfl⟩
  have one : (1 : Y→ℝ)∈V := by
    have form : S.row x₀*S.row x₀=1 := by ext y; exact (pow_two _).symm.trans (signs x₀ y)
    exact form ▸ row x₀
  have incl : degreeSpace (points S x₀) 1≤V := by
    apply span_le.mpr
    rintro _ ⟨s,sz,rfl⟩
    rcases Nat.le_or_eq_of_le_succ sz with e|e
    · have es : s=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
      simpa only [es,BooleanMomentSpace.empty] using one
    · obtain ⟨x,rfl⟩ := card_eq_one.mp e
      have form : mono (points S x₀) {x}=(1/2:ℝ) • (1-(S.row x₀)*(S.row x)) := by
        ext y
        change _=(1/2:ℝ)*(1-S x₀ y*S x y)
        rw [one_var S x₀ x y signs]
        ring
      rw [form]
      exact V.smul_mem _ (V.sub_mem one (row x))
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le _ _)

/-- Every degree-two Boolean monomial is a linear combination of raw row
products, including the constant and the linear terms. -/
theorem second_rank (S : Matrix X Y ℝ) (x₀ : X) (signs : ∀ x y,(S x y)^2=1) :
    Module.finrank ℝ (degreeSpace (points S x₀) 2) ≤ (moments S).rank := by
  classical
  let V := span ℝ (Set.range (moments S).row)
  let R (x x' : X) := (moments S).row (x,x')
  have row (x x' : X) : R x x' ∈ V := subset_span ⟨(x,x'),rfl⟩
  have one : (1 : Y→ℝ)∈V := by
    have form : R x₀ x₀=1 := by ext y; exact (pow_two _).symm.trans (signs x₀ y)
    exact form ▸ row x₀ x₀
  have single (x : X) : mono (points S x₀) {x}∈V := by
    have form : mono (points S x₀) {x}=(1/2:ℝ) • (1-R x₀ x) := by
      ext y
      change _=(1/2:ℝ)*(1-S x₀ y*S x y)
      rw [one_var S x₀ x y signs]
      ring
    rw [form]
    exact V.smul_mem _ (V.sub_mem one (row x₀ x))
  have pair (x z : X) : mono (points S x₀) {x,z}∈V := by
    have form : mono (points S x₀) {x,z}=(1/4:ℝ) • (1-R x₀ x-R x₀ z+R x z) := by
      rw [show ({x,z}:Finset X)={x}∪{z} by ext j; simp,BooleanMomentSpace.union]
      ext y
      change mono (points S x₀) {x} y*mono (points S x₀) {z} y=(1/4:ℝ)*(1-S x₀ y*S x y-S x₀ y*S z y+S x y*S z y)
      rw [one_var S x₀ x y signs,one_var S x₀ z y signs]
      linear_combination (S x y*S z y/4)*(signs x₀ y)
    rw [form]
    exact V.smul_mem _ (V.add_mem (V.sub_mem (V.sub_mem one (row x₀ x)) (row x₀ z)) (row x z))
  have incl : degreeSpace (points S x₀) 2≤V := by
    apply span_le.mpr
    rintro _ ⟨s,sz,rfl⟩
    rcases Nat.le_or_eq_of_le_succ sz with h|h
    · rcases Nat.le_or_eq_of_le_succ h with e|e
      · have es : s=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
        simpa only [es,BooleanMomentSpace.empty] using one
      · obtain ⟨x,rfl⟩ := card_eq_one.mp e
        exact single x
    · obtain ⟨x,z,_,rfl⟩ := card_eq_two.mp h
      exact pair x z
  rw [Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono incl

/-- A normalized profile has at most two lifts to a sign column. -/
theorem profile_count [DecidableEq X] (M : Matrix X Y ℤ) (x₀ : X) :
    (SignSubspaceLookup.columns M).card ≤ 2*(univ.image (points (MultiplicativeFoldProtocol.signMatrix M) x₀)).card := by
  classical
  let S := MultiplicativeFoldProtocol.signMatrix M
  let P := univ.image (points S x₀)
  let code (v : X→ℝ) := (decide (v x₀=1),profile v x₀)
  have lands (v : X→ℝ) (hv : v∈SignSubspaceLookup.columns M) : code v∈(univ : Finset Bool)×ˢP := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩
  have inject : (SignSubspaceLookup.columns M : Set (X→ℝ)).InjOn code := by
    intro v hv w hw same
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    have bit : (S x₀ y=1) ↔ (S x₀ z=1) := by
      simpa only [code,decide_eq_decide] using congrArg Prod.fst same
    have sq (x : X) (b : Y) : (S x b)^2=1 := QuadraticColumnProtocol.entry_square M x b
    have anchor : S x₀ y=S x₀ z := by
      rcases signs_of_sq (sq x₀ y) with h|h
      · exact h.trans (bit.mp h).symm
      · rcases signs_of_sq (sq x₀ z) with g|g
        · linarith [bit.mpr g]
        · exact h.trans g.symm
    funext x
    have flag : (S x₀ y*S x y = -1) ↔ (S x₀ z*S x z = -1) := by
      have eqn := congrArg (fun c : Bool×Finset X ↦ x∈c.2) same
      simpa only [code,profile,mem_filter,mem_univ,true_and,Matrix.col_apply,eq_iff_iff] using eqn
    change S x y=S x z
    rw [anchor] at flag
    rcases signs_of_sq (sq x₀ z) with a|a <;> rcases signs_of_sq (sq x y) with b|b <;>
      rcases signs_of_sq (sq x z) with c|c <;> norm_num [a,b,c] at *
  simpa only [card_product,card_univ,Fintype.card_bool] using card_le_card_of_injOn code lands inject

end
end LogRank.NormalizedSignMoments
