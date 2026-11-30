import Mathlib.Logic.Function.Basic

namespace DyadicLeading

variable {I J K : Type*}

/-- Nonzero binary vector, expressed as a nonempty support. -/
def hasOne (v : I → Bool) : Prop := ∃ i, v i = true

def agree (a b c : I → Bool) : Prop := a = c ∧ b = c

def sumTo (a b c : I → Bool) : Prop := ∀ i, (a i ^^ b i) = c i

def outer (a : I → Bool) (b : J → Bool) : I × J → Bool :=
  fun p => a p.1 && b p.2

private theorem distribute (a b c : Bool) :
    ((a && b) ^^ (a && c)) = (a && (b ^^ c)) := by
  cases a <;> rfl

private theorem isolate (u w a b : Bool) (h : ((u && a) ^^ b) = (w && a)) :
    b = ((u ^^ w) && a) := by
  revert h
  cases u <;> cases w <;> cases a <;> cases b <;> decide

theorem outer_nonzero {a : I → Bool} {b : J → Bool}
    (ha : hasOne a) (hb : hasOne b) : hasOne (outer a b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact ⟨(i,j), by simp [outer,hi,hj]⟩

/-- A nonzero binary outer product uniquely determines both its factors. -/
theorem outer_unique {a c : I → Bool} {b d : J → Bool}
    (hc : hasOne c) (hd : hasOne d)
    (h : ∀ i j, (a i && b j) = (c i && d j)) : a = c ∧ b = d := by
  obtain ⟨i₀, hi⟩ := hc
  obtain ⟨j₀, hj⟩ := hd
  have pivot : (a i₀ && b j₀) = true := by simpa [hi,hj] using h i₀ j₀
  obtain ⟨hai, hbj⟩ := Bool.and_eq_true_iff.mp pivot
  exact ⟨funext fun i => by simpa [hbj,hj] using h i j₀,
         funext fun j => by simpa [hai,hi] using h i₀ j⟩

private theorem independent_side {a b c : I → Bool} {x y z : J → Bool}
    (hb : hasOne b) (hx : hasOne x) (hy : hasOne y)
    (i₀ : I) (ha₀ : a i₀ = true) (hb₀ : b i₀ = false)
    (h : ∀ i j, ((a i && x j) ^^ (b i && y j)) = (c i && z j)) :
    agree x y z := by
  obtain ⟨j₀,hx₀⟩ := hx
  have pivot : (c i₀ && z j₀) = true := by
    simpa [ha₀,hb₀,hx₀] using (h i₀ j₀).symm
  have hc₀ := (Bool.and_eq_true_iff.mp pivot).1
  have hxz : x = z := funext fun j => by
    simpa [ha₀,hb₀,hc₀] using h i₀ j
  obtain ⟨i₁,hb₁⟩ := hb
  have hyz (j : J) : y j = ((a i₁ ^^ c i₁) && z j) := by
    apply isolate
    simpa [hb₁,hxz] using h i₁ j
  obtain ⟨j₁,hy₁⟩ := hy
  have co : (a i₁ ^^ c i₁) = true :=
    (Bool.and_eq_true_iff.mp (show ((a i₁ ^^ c i₁) && z j₁) = true by
      rw [← hyz,hy₁])).1
  exact ⟨hxz, funext fun j => by simpa [co] using hyz j⟩

/-- A binary three-element circuit of rank-one matrices lies on one ruling:
    one factor is common and the other factors are related by addition. -/
theorem matrix_circuit {a b c : I → Bool} {x y z : J → Bool}
    (ha : hasOne a) (hb : hasOne b) (hc : hasOne c)
    (hx : hasOne x) (hy : hasOne y) (hz : hasOne z)
    (h : ∀ i j, ((a i && x j) ^^ (b i && y j)) = (c i && z j)) :
    (agree a b c ∧ sumTo x y z) ∨ (agree x y z ∧ sumTo a b c) := by
  classical
  by_cases eq : a = b
  · subst b
    obtain ⟨hac,hxyz⟩ := outer_unique hc hz
      (a := a) (b := fun j => x j ^^ y j) (fun i j => by
        rw [← distribute]
        exact h i j)
    exact Or.inl ⟨⟨hac,hac⟩,fun j => congrFun hxyz j⟩
  · have ex : ∃ i, a i ≠ b i := Function.ne_iff.mp eq
    obtain ⟨i,hi⟩ := ex
    have all : agree x y z := by
      cases ha₀ : a i <;> cases hb₀ : b i
      · exact False.elim (hi (ha₀.trans hb₀.symm))
      · obtain ⟨hyz,hxz⟩ := independent_side ha hy hx i hb₀ ha₀
          (fun t j => by rw [Bool.xor_comm]; exact h t j)
        exact ⟨hxz,hyz⟩
      · exact independent_side hb hx hy i ha₀ hb₀ h
      · exact False.elim (hi (ha₀.trans hb₀.symm))
    obtain ⟨j,hj⟩ := hz
    exact Or.inr ⟨all,fun i => by simpa [all.1,all.2,hj] using h i j⟩

/-- In the varying direction, some two coordinates give an odd minor. Its lift
    is the unit minor needed for the divided-triple calculation. -/
theorem varying_minor {a b c : I → Bool}
    (ha : hasOne a) (hb : hasOne b) (hc : hasOne c) (h : sumTo a b c) :
    ∃ p q, ((a p && b q) ^^ (b p && a q)) = true := by
  obtain ⟨p,hp⟩ := hc
  have diff := (h p).trans hp
  cases hap : a p <;> cases hbp : b p
  · simp [hap,hbp] at diff
  · obtain ⟨q,hq⟩ := ha
    exact ⟨p,q,by simp [hap,hbp,hq]⟩
  · obtain ⟨q,hq⟩ := hb
    exact ⟨p,q,by simp [hap,hbp,hq]⟩
  · simp [hap,hbp] at diff

/-- The three nonzero leading products of a cancelling binary triple agree in
    two directions. In the remaining direction their vectors add to zero. -/
theorem three_product_circuit {a₁ a₂ a₃ : I → Bool}
    {b₁ b₂ b₃ : J → Bool} {c₁ c₂ c₃ : K → Bool}
    (ha₁ : hasOne a₁) (ha₂ : hasOne a₂) (ha₃ : hasOne a₃)
    (hb₁ : hasOne b₁) (hb₂ : hasOne b₂) (hb₃ : hasOne b₃)
    (hc₁ : hasOne c₁) (hc₂ : hasOne c₂) (hc₃ : hasOne c₃)
    (h : ∀ i j k, ((a₁ i && (b₁ j && c₁ k)) ^^ (a₂ i && (b₂ j && c₂ k))) =
      (a₃ i && (b₃ j && c₃ k))) :
    (sumTo a₁ a₂ a₃ ∧ agree b₁ b₂ b₃ ∧ agree c₁ c₂ c₃) ∨
    (agree a₁ a₂ a₃ ∧ sumTo b₁ b₂ b₃ ∧ agree c₁ c₂ c₃) ∨
    (agree a₁ a₂ a₃ ∧ agree b₁ b₂ b₃ ∧ sumTo c₁ c₂ c₃) := by
  obtain lhs | rhs := matrix_circuit ha₁ ha₂ ha₃
    (outer_nonzero hb₁ hc₁) (outer_nonzero hb₂ hc₂) (outer_nonzero hb₃ hc₃)
    (fun i p => h i p.1 p.2)
  · obtain left | right := matrix_circuit hb₁ hb₂ hb₃ hc₁ hc₂ hc₃ (fun j k => lhs.2 (j,k))
    · exact Or.inr (Or.inr ⟨lhs.1,left.1,left.2⟩)
    · exact Or.inr (Or.inl ⟨lhs.1,right.2,right.1⟩)
  · obtain ⟨hb₁₃,hc₁₃⟩ := outer_unique hb₃ hc₃ (fun j k => congrFun rhs.1.1 (j,k))
    obtain ⟨hb₂₃,hc₂₃⟩ := outer_unique hb₃ hc₃ (fun j k => congrFun rhs.1.2 (j,k))
    exact Or.inl ⟨rhs.2,⟨hb₁₃,hb₂₃⟩,⟨hc₁₃,hc₂₃⟩⟩

#print axioms outer_unique
#print axioms varying_minor
#print axioms matrix_circuit
#print axioms three_product_circuit

end DyadicLeading
