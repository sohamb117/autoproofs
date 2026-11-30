import proofs.Antihydra.AcceleratedFold

namespace Antihydra.AcceleratedFoldReduce

open Finset AcceleratedFold

/-- Total number of events recorded by the cyclic buckets. -/
def total {d : ℕ} (f : Fin d → ℕ) : ℕ := ∑ i, f i

/-- Weighted numerator for a single period of d buckets. -/
def value {d : ℕ} (f : Fin d → ℕ) : ℕ := ∑ i, f i * weight d i.val

private def previous {d : ℕ} (i : Fin d) : Fin d :=
  ⟨if i.val=0 then d-1 else i.val-1,by split <;> have := i.isLt <;> omega⟩

/-- Three contributions at a bucket have the residue of two at its cyclic
predecessor. At the wraparound the two weights differ by the modulus. -/
private theorem move_weight {d : ℕ} (i : Fin d) :
    Nat.ModEq (modulus d) (3 * weight d i.val) (2 * weight d (previous i).val) := by
  have hd := i.isLt
  by_cases zero : i.val=0
  · have exp : d-1+1=d := by omega
    have left : 3*weight d i.val=3^d := by
      simp only [weight,zero,pow_zero,one_mul,Nat.sub_zero]
      rw [Nat.mul_comm,← pow_succ,exp]
    have right : 2*weight d (previous i).val=2^d := by
      simp only [weight,previous,zero,if_true,Nat.sub_self,pow_zero,mul_one]
      rw [Nat.mul_comm,←pow_succ,exp]
    rw [left,right]
    exact Nat.modEq_sub (Nat.pow_le_pow_left (by decide : 2≤3) d)
  · have e1 : i.val-1+1=i.val := by omega
    have e2 : d-1-(i.val-1)=(d-1-i.val)+1 := by omega
    have id : 3*weight d i.val = 2*weight d (previous i).val := by
      simp only [weight,previous,if_neg zero,e2,pow_succ]
      rw [show 2^i.val=2^(i.val-1)*2 by rw [←pow_succ,e1]]
      ring
    exact id ▸ Nat.ModEq.refl _

private def addAt {d : ℕ} (f : Fin d → ℕ) (j : Fin d) (n : ℕ) (i : Fin d) :=
  f i + if i=j then n else 0

private lemma total_addAt {d : ℕ} (f : Fin d → ℕ) (j : Fin d) (n : ℕ) :
    total (addAt f j n) = total f+n := by simp [total,addAt,sum_add_distrib]

private lemma value_addAt {d : ℕ} (f : Fin d → ℕ) (j : Fin d) (n : ℕ) :
    value (addAt f j n) = value f+n*weight d j.val := by
  simp [value,addAt,add_mul,ite_mul,sum_add_distrib]

private lemma shorten {d : ℕ} (f : Fin d → ℕ) (j : Fin d) (heavy : 3 ≤ f j) :
    ∃ g : Fin d → ℕ, Nat.ModEq (modulus d) (value f) (value g) ∧ total g+1=total f := by
  let b (i : Fin d) := if i=j then f i-3 else f i
  have decomp : addAt b j 3 = f := by
    funext i
    by_cases h : i=j
    · subst i
      simp [b,addAt]
      omega
    · simp [b,addAt,h]
  refine ⟨addAt b (previous j) 2,?_,?_⟩
  · calc
      value f = value b+3*weight d j.val := decomp ▸ value_addAt b j 3
      _ ≡ value b+2*weight d (previous j).val [MOD modulus d] := (move_weight j).add_left _
      _ = value (addAt b (previous j) 2) := (value_addAt _ _ _).symm
  · have h : total f=total b+3 := decomp ▸ total_addAt b j 3
    rw [total_addAt,h]

/-- Repeatedly replacing three chips by two in the preceding bucket
terminates, preserving the folded residue and decreasing the count at each move. -/
theorem stabilize {d : ℕ} (_hd : 0<d) (f : Fin d → ℕ) :
    ∃ g : Fin d → ℕ, (∀ i, g i ≤ 2) ∧
      Nat.ModEq (modulus d) (value f) (value g) ∧ total g ≤ total f := by
  classical
  by_cases stable : ∀ i, f i ≤ 2
  · exact ⟨f,stable,Nat.ModEq.refl _,le_rfl⟩
  · push_neg at stable
    obtain ⟨j,hj⟩ := stable
    obtain ⟨h,same,drop⟩ := shorten f j hj
    obtain ⟨g,done,last,le⟩ := stabilize _hd h
    exact ⟨g,done,same.trans last,le.trans (by omega)⟩
termination_by total f
decreasing_by omega

#print axioms stabilize

end Antihydra.AcceleratedFoldReduce
