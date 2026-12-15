import proofs.LogRank.BranchingAnchorFlat

/-! Two physical anchors can distinguish the inputs that follow one fixed
root-to-leaf path and have positive terminal sign. Taking this cell on
both sides produces a monochromatic rectangle of relative area 1/(4r). -/

namespace LogRank.BranchingTwoAnchorCorner

open BranchingAnchorTable Finset
noncomputable section

/-- The anchors differ at the leftmost leaf only. -/
def anchor : (n : ℕ) → Bool → Input n
  | 0,b => b
  | n+1,b => (false,anchor n b,anchor n false)

private def follows : (n : ℕ) → Input n → Bool
  | 0,b => !b
  | n+1,x => !x.1 && follows n x.2.1

/-- The positive and negative signs at the two respective physical anchors
are exactly the inputs using only the left branches with a positive leaf. -/
theorem detected (n : ℕ) (y : Input n) :
    follows n y = true ↔ table n (anchor n false) y=1 ∧ table n (anchor n true) y= -1 := by
  induction n with
  | zero => cases y <;> norm_num [follows,anchor,table,signBit]
  | succ n ih =>
    rcases y with ⟨b,u,v⟩
    cases b
    · simpa [follows,anchor,table] using ih u
    · simp [follows,anchor,table]
      intro h; rw [h]; norm_num

private theorem positive (n : ℕ) (x y : Input n) (hx : follows n x=true) (hy : follows n y=true) :
    table n x y=1 := by
  induction n with
  | zero =>
    cases x <;> cases y <;> simp_all [follows,table,signBit]
  | succ n ih =>
    rcases x with ⟨b,u,v⟩
    rcases y with ⟨c,s,t⟩
    cases b <;> cases c <;> simp_all [follows,table]

def cell (n : ℕ) : Finset (Input n) :=
  univ.filter (fun x ↦ table n (anchor n false) x=1 ∧ table n (anchor n true) x= -1)

@[simp] private theorem cell_mem (n : ℕ) (x : Input n) : x∈cell n ↔ follows n x=true := by
  simp [cell,detected]

/-- Each side of the rectangle is explicitly the two-anchor response cell. -/
theorem monochromatic (n : ℕ) (x y : Input n) (hx : x∈cell n) (hy : y∈cell n) :
    table n x y=1 :=
  positive n x y ((cell_mem n x).mp hx) ((cell_mem n y).mp hy)

private theorem probability (n : ℕ) :
    mean (fun x : Input n ↦ if follows n x then (1:ℝ) else 0)=1/2^(n+1) := by
  induction n with
  | zero =>
    change mean (fun x : Bool ↦ if !x then (1:ℝ) else 0)=_
    rw [mean_bool]; norm_num
  | succ n ih =>
    rw [mean_node]
    simp only [follows,Bool.not_false,Bool.true_and,mean_const,Bool.not_true,Bool.false_and,
      Bool.false_eq_true,ite_false,add_zero,ih,pow_succ]
    ring

theorem side_size (n : ℕ) : 2^(n+1)*(cell n).card=Fintype.card (Input n) := by
  classical
  have h := probability n
  have count : (∑ x : Input n,if follows n x then (1:ℝ) else 0)=((cell n).card:ℝ) := by
    have e : univ.filter (fun x : Input n ↦ follows n x=true)=cell n := by ext x; simp
    simp [e]
  rw [mean,count] at h
  have pos : (Fintype.card (Input n):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr := (div_eq_div_iff pos (by positivity)).mp h
  exact_mod_cast (show (2:ℝ)^(n+1)*(cell n).card=Fintype.card (Input n) by linarith)

/-- The exact count in terms of the real rank is valid at every depth. -/
theorem relative_area (n : ℕ) :
    4*(Matrix.rank (table n : Matrix (Input n) (Input n) ℝ))*(cell n).card^2=
      (Fintype.card (Input n))^2 := by
  have h : (2^(n+1):ℕ)^2=4*4^n := by
    rw [←pow_mul,Nat.mul_comm (n+1) 2,pow_mul]
    norm_num [pow_succ,Nat.mul_comm]
  rw [BranchingAnchorFlat.rank_eq,←h,←mul_pow,side_size]

end
end LogRank.BranchingTwoAnchorCorner
