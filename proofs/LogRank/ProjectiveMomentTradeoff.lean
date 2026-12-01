import proofs.LogRank.AnchoredSignTable
import proofs.LogRank.SymmetricMomentBound
import proofs.LogRank.BooleanRawDegree

/-! Fixing one anchor on each side converts a sign configuration into a
Boolean configuration of rank smaller by one. This lowers the ambient
symmetric-power dimension in the simultaneous growth inequality. -/

namespace LogRank.ProjectiveMomentTradeoff

open Matrix Finset HigherSignMoments NormalizedSignMoments AnchoredSignTable

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem raw_scale (S : Matrix X Y ℝ) (u : X→ℝ) (v : Y→ℝ) (du : ∀ x,u x≠0) (dv : ∀ y,v y≠0) (d : ℕ) :
    (raw (scale S u v) d).rank=(raw S d).rank := by
  let left (w : Fin d→X) := ∏ i,u (w i)
  have rep : raw (scale S u v) d=scale (raw S d) left (fun y ↦ (v y)^d) := by
    ext w y
    simp [raw,scale,left,Finset.prod_mul_distrib]
  rw [rep,scale_rank _ _ _ (fun w ↦ Finset.prod_ne_zero_iff.mpr (fun i _ ↦ du (w i))) (fun y ↦ pow_ne_zero d (dv y))]

theorem dephase_rank (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (d : ℕ) :
    (raw (dephase S x₀ y₀) d).rank=(raw S d).rank := by
  have nz (x : X) (y : Y) : S x y≠0 := by intro zero; have sq := signs x y; rw [zero] at sq; norm_num at sq
  have rep : dephase S x₀ y₀ = scale S (fun x ↦ S x y₀*S x₀ y₀) (fun y ↦ S x₀ y) := by ext x y; unfold dephase scale; ring
  rw [rep,raw_scale _ _ _ (fun x ↦ mul_ne_zero (nz x y₀) (nz x₀ y₀)) (nz x₀)]

/-- Each positive-degree raw product rank includes exactly one extra
constant direction after the two anchors are fixed. -/
theorem degree_split (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (d : ℕ) (positive : 0<d) :
    (raw S d).rank=(raw (boolean S x₀ y₀) d).rank+1 := by
  classical
  let E := dephase S x₀ y₀
  let p := points E x₀
  have zero : p y₀=∅ := by
    ext x
    norm_num [p,points,profile,E,Matrix.col_apply,col_one S x₀ y₀ signs]
  have rep : BooleanRawDegree.table p=boolean S x₀ y₀ := by
    ext x y
    rw [BooleanRawDegree.entry]
    change (if x∈points (dephase S x₀ y₀) x₀ y then (1:ℝ) else 0)=(1-dephase S x₀ y₀ x y)/2
    simp only [points,profile,mem_filter,mem_univ,true_and,Matrix.col_apply,row_one S x₀ y₀ signs,one_mul]
    have sq := square S x₀ y₀ signs x y
    split <;> rename_i h
    · rw [h]; norm_num
    · have fact : (dephase S x₀ y₀ x y-1)*(dephase S x₀ y₀ x y+1)=0 := by nlinarith
      rcases mul_eq_zero.mp fact with z|z
      · linarith
      · exact (h (by linarith)).elim
  rw [←dephase_rank S x₀ y₀ signs d,←HigherSignMoments.degree_rank E x₀ (square S x₀ y₀ signs) d]
  exact (BooleanRawDegree.degree_rank p y₀ zero d positive).trans (by rw [rep])

/-- A bound on both orientations, using the symmetric power of rank r−1.
It holds for every nonempty sign table at every positive degree. -/
theorem bound (S : Matrix X Y ℝ) (x₀ : X) (y₀ : Y) (signs : ∀ x y,(S x y)^2=1) (d : ℕ) (positive : 0<d) :
    (raw S d).rank+(raw S.transpose d).rank ≤ (S.rank-1+d-1).choose d+S.rank+1 := by
  let B := boolean S x₀ y₀
  have dual : boolean S.transpose y₀ x₀=B.transpose := by
    ext y x
    simp only [B,boolean,dephase,Matrix.transpose_apply]
    ring
  have tr := degree_split S.transpose y₀ x₀ (fun y x ↦ signs x y) d positive
  rw [dual] at tr
  have ordinary := rank_split S x₀ y₀ signs
  change S.rank=B.rank+1 at ordinary
  have same : SymmetricMomentBound.entryPower B d = B := by
    ext x y
    change (B x y)^d=B x y
    rcases AnchoredSignTable.binary S x₀ y₀ signs x y with h|h <;> change B x y=_ at h <;> simp [h,positive.ne']
  have pair := SymmetricMomentBound.arbitrary B d
  rw [same] at pair
  rw [degree_split S x₀ y₀ signs d positive,tr,ordinary,Nat.add_sub_cancel]
  change (raw B d).rank+1+((raw B.transpose d).rank+1) ≤ (B.rank+d-1).choose d+(B.rank+1)+1
  omega

end LogRank.ProjectiveMomentTradeoff
