import proofs.LogRank.BranchingAnchorBounds
import proofs.LogRank.BranchingCharacterMGF

/-! Any number of physical answers may specify the column set. Expanding
its indicator costs one in the sum of absolute coefficients. The resulting
bound retains a factor of the column mass, so very rare answer patterns
can still cut out large-bias rectangles. -/
namespace LogRank.BranchingAnswerFiber

open Finset BranchingAnchorTable BranchingCharacterMGF
open scoped Classical
noncomputable section

def cell (n : ℕ) : List (Input n×Bool)→Finset (Input n)
  | [] => univ
  | (a,b)::rest => (cell n rest).filter (fun y ↦ table n a y=signBit b)

def mask (n : ℕ) (anchors : List (Input n)) (tests : List (Input n×Bool)) : Input n→ℝ :=
  fun y ↦ if y∈cell n tests then character n anchors y else 0

private theorem split_mask (n : ℕ) (anchors : List (Input n)) (tests : List (Input n×Bool))
    (a : Input n) (b : Bool) :
    mask n anchors ((a,b)::tests)=(1/2:ℝ) •
      (mask n anchors tests+signBit b • mask n (a::anchors) tests) := by
  funext y
  by_cases h:y∈cell n tests
  · rcases signs n a y with hval|hval <;> cases b <;>
      norm_num [mask,cell,h,hval,character,signBit,Pi.smul_apply] <;> ring
  · simp [mask,cell,h]

/-- Averaging each answer test cannot increase the largest absolute
value certified for a physical character. -/
theorem expansion (n : ℕ) (L : (Input n→ℝ)→ₗ[ℝ] ℝ) (B : ℝ)
    (bound : ∀ as,|L (character n as)|≤B) (as : List (Input n)) (tests : List (Input n×Bool)) :
    |L (mask n as tests)|≤B := by
  induction tests generalizing as with
  | nil =>
    have same : mask n as []=character n as := by funext y; simp [mask,cell]
    rw [same]; exact bound as
  | cons ab tests ih =>
    obtain ⟨a,b⟩ := ab
    rw [split_mask,map_smul,map_add,map_smul]
    simp only [smul_eq_mul,abs_mul,abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
    have h := abs_add_le (L (mask n as tests)) (signBit b*L (mask n (a::as) tests))
    have unit : |signBit b|=1 := by cases b <;> norm_num [signBit]
    rw [abs_mul,unit,one_mul] at h
    linarith [ih as,ih (a::as)]

def charge (n : ℕ) (R : Finset (Input n)) : (Input n→ℝ)→ₗ[ℝ] ℝ where
  toFun f := (∑ x∈R,mean (fun y ↦ table n x y*f y))/(R.card:ℝ)
  map_add' f g := by simp [mean,mul_add,sum_add_distrib,add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (table n _ _) c,mean_lmul,←mul_sum]
    ring

/-- The actual conditional mean on R×C, with the usual zero convention
when a set is empty. -/
def bias (n : ℕ) (R C : Finset (Input n)) :=
  (∑ x∈R,(∑ y∈C,table n x y)/(C.card:ℝ))/(R.card:ℝ)

private theorem charge_cell (n : ℕ) (R : Finset (Input n)) (tests : List (Input n×Bool))
    (alive : (cell n tests).Nonempty) :
    charge n R (mask n [] tests)=((cell n tests).card:ℝ)/(Fintype.card (Input n):ℝ)*bias n R (cell n tests) := by
  classical
  let C := cell n tests
  have cpos : (C.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr alive).ne'
  have inner (x : Input n) : mean (fun y ↦ table n x y*mask n [] tests y)=
      (C.card:ℝ)/(Fintype.card (Input n):ℝ)*((∑ y∈C,table n x y)/(C.card:ℝ)) := by
    have same (y : Input n) : table n x y*mask n [] tests y=if y∈C then table n x y else 0 := by
      by_cases h:y∈C <;> simp [mask,C,character] at h ⊢
    unfold mean
    simp_rw [same]
    rw [←Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    field_simp
    ring
  change (∑ x∈R,mean (fun y ↦ table n x y*mask n [] tests y))/(R.card:ℝ)=_
  simp_rw [inner]
  rw [←mul_sum]
  unfold bias
  dsimp only [C]
  ring

/-- For row mass α and physical-answer fiber mass β, the bound is
2ⁿ β |bias| ≤ √(n+1) log(2/α). It is uniform in the number of anchors. -/
theorem physical_fiber (n : ℕ) (R : Finset (Input n)) (row : R.Nonempty)
    (tests : List (Input n×Bool)) (alive : (cell n tests).Nonempty) :
    (2:ℝ)^n*((cell n tests).card/(Fintype.card (Input n):ℝ))*|bias n R (cell n tests)|≤
      Real.sqrt (n+1)*Real.log (2*(Fintype.card (Input n):ℝ)/(R.card:ℝ)) := by
  let h := Real.sqrt ((n:ℝ)+1)
  have hone : 1≤h := (Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hp : 0<h := by linarith
  have square : h^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
  let t := 1/h
  have window : ((n:ℝ)+1)*t^2≤1 := by rw [←square]; dsimp [t]; field_simp
  have thi : t≤1 := (div_le_iff₀ hp).mpr (by simpa using hone)
  have tpos : 0≤t := by dsimp [t]; positivity
  let L := ((2:ℝ)^n) • charge n R
  let B := h*Real.log (2*(Fintype.card (Input n):ℝ)/(R.card:ℝ))
  have charbound (as : List (Input n)) : |L (character n as)|≤B := by
    let Z (x : Input n) := (2:ℝ)^n*response n as x
    have mg (v : ℝ) (size : |v|≤1) (time : ((n:ℝ)+1)*v^2≤1) :
        mean (fun x ↦ Real.exp (v*Z x))≤2 := by
      have bound := character_mgf n as v
      have same (j : ℕ) : BranchingAnchorTable.mgf j v=BranchingAnchorMGF.G j v := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [BranchingAnchorTable.mgf,BranchingAnchorMGF.G,ih]
      have old := BranchingAnchorMGF.small_bound n v size time
      have d : (2:ℝ)/((n:ℝ)+2)≤1 := (div_le_iff₀ (by positivity)).mpr (by simp)
      rw [same] at bound
      have more := bound.trans old
      simpa only [Z,←mul_assoc] using more.trans (by linarith : (1:ℝ)+2/(n+2)≤2)
    have pos := mg t (by rwa [abs_of_nonneg tpos]) window
    have neg := mg (-t) (by rwa [abs_neg,abs_of_nonneg tpos]) (by simpa using window)
    have e := BranchingAnchorMGF.uniform_event Z R row t 2 (by norm_num) pos neg
    have scaled := mul_le_mul_of_nonneg_left e hp.le
    change |(2:ℝ)^n*((∑ x∈R,response n as x)/(R.card:ℝ))|≤B
    rw [show (2:ℝ)^n*((∑ x∈R,response n as x)/(R.card:ℝ))=(∑ x∈R,Z x)/(R.card:ℝ) by
      simp only [Z,←mul_sum]; ring]
    simpa [t,B,←mul_assoc,hp.ne'] using scaled
  have finish := expansion n L B charbound [] tests
  change |(2:ℝ)^n*charge n R (mask n [] tests)|≤B at finish
  rw [charge_cell n R tests alive,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ)≤2^n by positivity),
    abs_of_nonneg (show 0≤((cell n tests).card:ℝ)/(Fintype.card (Input n):ℝ) by positivity)] at finish
  simpa only [mul_assoc] using finish

end
end LogRank.BranchingAnswerFiber
