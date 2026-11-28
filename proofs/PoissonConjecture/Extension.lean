import proofs.PoissonConjecture.Canonical

noncomputable section
namespace Autoproofs.Poisson
open MvPolynomial
variable {n : ℕ}

/-- Insert a new coordinate-momentum pair at index zero. -/
def shift (i : Var n) : Var (n+1) := (i.1,i.2.succ)

private theorem shift_injective : Function.Injective (@shift n) := by
  intro ⟨a,i⟩ ⟨b,j⟩ h
  simpa [shift] using h

private theorem new_deriv_zero (b : Bool) (f : Poly n) :
    pderiv (b,(0 : Fin (n+1))) (rename shift f)=0 := by
  apply pderiv_eq_zero_of_not_mem_vars
  intro h
  obtain ⟨i,_,hi⟩ := mem_vars_rename _ _ h
  exact i.2.succ_ne_zero (congrArg Prod.snd hi)

theorem bracket_shift (f g : Poly n) :
    bracket (rename shift f) (rename shift g) = rename shift (bracket f g) := by
  unfold bracket
  rw [Fin.sum_univ_succ]
  simp only [new_deriv_zero,zero_mul,sub_self,zero_add,map_sum,map_sub,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← show shift (false,i)=(false,i.succ) from rfl,
    ← show shift (true,i)=(true,i.succ) from rfl, pderiv_rename shift_injective]

private def extendImages (v : Var n → Poly n) (j : Var (n+1)) : Poly (n+1) :=
  Fin.cases (X (j.1,0)) (fun i => rename shift (v (j.1,i))) j.2

private def extendPoint (v : Var n → ℂ) (j : Var (n+1)) : ℂ :=
  Fin.cases 0 (fun i => v (j.1,i)) j.2

private theorem images_shift (v : Var n → Poly n) (g : Poly n) :
    aeval (extendImages v) (rename shift g) = rename shift (aeval v g) := by
  rw [aeval_rename]
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i h =>
    simp only [map_mul,aeval_X,rename_X,h]
    rfl

private theorem old_new (f : Poly n) (b : Bool) :
    bracket (rename shift f) (X (b,(0 : Fin (n+1))))=0 := by
  cases b <;> simp [bracket_x_right,bracket_p_right,new_deriv_zero]

/-- Extend a witness by the identity on the new pair. -/
def Witness.extend (w : Witness n) : Witness (n+1) where
  images := extendImages w.images
  leftPoint := extendPoint w.leftPoint
  rightPoint := extendPoint w.rightPoint
  distinct := by
    intro h
    apply w.distinct
    funext i
    exact congrFun h (shift i)
  collide := by
    rintro ⟨b,i⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [extendImages,extendPoint]
    · simpa [extendImages,aeval_rename,show ∀ (v : Var n → ℂ), extendPoint v ∘ shift=v from fun _ => rfl]
        using w.collide (b,j)
  canonical := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · cases a <;> cases b <;> simp [extendImages,bracket_x_right,bracket_p_right,pderiv_X,Pi.single_apply]
    · rw [show X (b,j.succ) = rename shift (X (b,j) : Poly n) from by simp [rename_X,shift]]
      simp only [extendImages,Fin.cases_zero,Fin.cases_succ,bracket_swap (X (a,0)),old_new,
        neg_zero,map_zero]
    · rw [show X (a,i.succ) = rename shift (X (a,i) : Poly n) from by simp [rename_X,shift]]
      simp only [extendImages,Fin.cases_succ,Fin.cases_zero,old_new,map_zero]
    · rw [show X (a,i.succ) = rename shift (X (a,i) : Poly n) from by simp [rename_X,shift],
          show X (b,j.succ) = rename shift (X (b,j) : Poly n) from by simp [rename_X,shift]]
      simp only [extendImages,Fin.cases_succ,bracket_shift,w.canonical,images_shift]

end Autoproofs.Poisson
