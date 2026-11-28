import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Autoproofs.Rule164

abbrev Config := ℤ → Bool

/-- Rule 164 has exactly the three accepting neighborhoods 010, 101, 111. -/
def gate (a b c : Bool) : Bool := if b then a == c else a && c

theorem wolfram_number :
    ∀ a b c : Bool, gate a b c =
      (164 : ℕ).testBit (4*a.toNat+2*b.toNat+c.toNat) := by decide

def update (x : Config) : Config := fun i => gate (x (i-1)) (x i) (x (i+1))

def run (x : Config) : ℕ → Config
  | 0 => x
  | n+1 => update (run x n)

theorem run_add (x : Config) (a b : ℕ) : run x (a+b) = run (run x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,run,ih]; rfl

/-- The two zeros are at j-1 and j. -/
def Wall (x : Config) (j : ℤ) := x (j-1)=false ∧ x j=false

private theorem wall_step {x : Config} {j : ℤ} (h : Wall x j) : Wall (update x) j := by
  obtain ⟨a,b⟩ := h
  simp [Wall,update,gate,a,b]

theorem wall_forever {x : Config} {j : ℤ} (h : Wall x j) (t : ℕ) : Wall (run x t) j := by
  induction t with
  | zero => exact h
  | succ t ih => exact wall_step ih

private theorem trapped {x : Config} {j : ℤ} (h : Wall x j)
    (b : x (j+1)=true) (w : Wall x (j+3)) (t : ℕ) : run x t (j+1)=true := by
  induction t with
  | zero => exact b
  | succ t ih =>
    obtain ⟨_,left⟩ := wall_forever h t
    obtain ⟨right,_⟩ := wall_forever w t
    rw [show j+3-1=j+2 by omega] at right
    simp [run,update,gate,ih,left,right,show j+1+1=j+2 by omega]

private theorem advance {x : Config} {j : ℤ} (h : Wall x j) :
    Wall (run x 2) (j+1) ∨ (x (j+1)=true ∧ Wall x (j+3)) := by
  have dual := (wall_forever h 2).2
  by_cases a : x (j+1)=false
  · left
    apply wall_forever (x := x) (t := 2)
    exact ⟨by simpa using h.2,a⟩
  have b : x (j+1)=true := by cases v : x (j+1) <;> simp_all
  by_cases c : x (j+2)=true
  · left
    apply wall_step
    exact ⟨by simpa using (wall_step h).2,by simp [run,update,gate,b,h.2,c,show j+1+1=j+2 by omega]⟩
  have z : x (j+2)=false := by cases v : x (j+2) <;> simp_all
  by_cases d : x (j+3)=false
  · right; exact ⟨b,by simpa [Wall,show j+3-1=j+2 by omega] using And.intro z d⟩
  have e : x (j+3)=true := by cases v : x (j+3) <;> simp_all
  left
  refine ⟨by simpa using dual,?_⟩
  have a₁ : update x (j+1)=true := by simp [update,gate,b,z,h.2,show j+1+1=j+2 by omega]
  have a₂ : update x (j+2)=true := by
    simp [update,gate,b,z,e,show j+2-1=j+1 by omega,show j+2+1=j+3 by omega]
  change gate (update x (j+1-1)) (update x (j+1)) (update x (j+1+1))=false
  simp [gate,a₁,a₂,(wall_step h).2,show j+1+1=j+2 by omega]

/-- Once a 00 wall is d cells to the left, the cell is fixed by time 2d. -/
theorem fixed_from_wall (d : ℕ) (x : Config) (j : ℤ) (h : Wall x j)
    (t u : ℕ) (ht : 2*d≤t) (hu : 2*d≤u) :
    run x t (j+d)=run x u (j+d) := by
  induction d using Nat.strong_induction_on generalizing x j t u with
  | h d ih =>
    rcases d with _ | d
    · simp only [Nat.cast_zero,add_zero]; rw [(wall_forever h t).2,(wall_forever h u).2]
    rcases advance h with w | ⟨b,w⟩
    · have a := ih d (by omega) (run x 2) (j+1) w (t-2) (u-2) (by omega) (by omega)
      rw [← run_add,← run_add,show 2+(t-2)=t by omega,show 2+(u-2)=u by omega] at a
      simpa [Nat.cast_succ,add_assoc,add_left_comm,add_comm] using a
    · rcases d with _ | d
      · simpa using (trapped h b w t).trans (trapped h b w u).symm
      rcases d with _ | d
      · have a := (wall_forever w t).1.trans (wall_forever w u).1.symm
        simpa [show j+3-1=j+2 by omega] using a
      · have a := ih d (by omega) x (j+3) w t u (by omega) (by omega)
        convert a using 2 <;> push_cast <;> omega

/-- Finite propagation from data in the ordinary light cone. -/
theorem cone (x y : Config) (t : ℕ) (i : ℤ)
    (h : ∀ k, i-t≤k → k≤i+t → x k=y k) : run x t i = run y t i := by
  induction t generalizing i with
  | zero => exact h i (by simp) (by simp)
  | succ t ih =>
    change gate _ _ _ = gate _ _ _
    congr 1 <;> apply ih <;> intro k hl hr <;> apply h <;> push_cast <;> omega

/-- One cell can be queried using a number of initial cells independent of the requested time. -/
theorem predict (x : Config) (j : ℤ) (d t : ℕ) (h : Wall x j) :
    run x t (j+d) = run x (min t (2*d)) (j+d) := by
  by_cases ht : t≤2*d
  · rw [min_eq_left ht]
  · rw [min_eq_right (by omega : 2*d≤t)]
    exact fixed_from_wall d x j h t _ (by omega) le_rfl

/-- Examine disjoint pairs to the left. Stop as soon as either the time horizon
or a wall gives the shorter simulation. -/
def cutoff (x : Config) (i : ℤ) (t start : ℕ) : ℕ → ℕ
  | 0 => t
  | fuel+1 =>
    if t ≤ 4*start then t
    else if !x (i-2*start) && !x (i-2*start-1) then 4*start
    else cutoff x i t (start+1) fuel

theorem cutoff_correct (x : Config) (i : ℤ) (t start fuel : ℕ) :
    run x (cutoff x i t start fuel) i=run x t i := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    rw [cutoff]
    split
    · rfl
    split
    · rename_i h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      have wall : Wall x (i-2*start) := ⟨h.2,h.1⟩
      have q := fixed_from_wall (2*start) x _ wall (4*start) t (by omega) (by omega)
      simpa using q
    · apply ih

end Autoproofs.Rule164
