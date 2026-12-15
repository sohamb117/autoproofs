import proofs.LogRank.SpanOverlapCut

/-! A feature row records a Boolean mask on the points of a single line. -/

namespace LogRank.LineCubeSpan

variable {D U X : Type*} [Fintype U] [DecidableEq X]

/-- The points selected by one local Boolean mask. -/
def points (e : D → U ↪ X) (r : D × (U → Bool)) : Finset X :=
  (Finset.univ.filter (fun u ↦ r.2 u=true)).map (e r.1)

/-- A feature entry is the indicator of the selected point set. -/
def cube (K : Type*) [Zero K] [One K] (e : D → U ↪ X) : Matrix (D × (U → Bool)) X K :=
  fun r x ↦ if x∈points e r then 1 else 0

@[simp] theorem at_slot (K : Type*) [Zero K] [One K] (e : D → U ↪ X)
    (l : D) (b : U → Bool) (u : U) : cube K e (l,b) (e l u)=if b u=true then 1 else 0 := by
  have eqn : e l u ∈ points e (l,b) ↔ b u=true := by simp [points]
  simp only [cube,eqn]

theorem off_line (K : Type*) [Zero K] [One K] (e : D → U ↪ X)
    (l : D) (b : U → Bool) (x : X) (h : x ∉ Set.range (e l)) : cube K e (l,b) x=0 := by
  have out : x ∉ points e (l,b) := by
    rintro inc
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp inc
    exact h ⟨u,rfl⟩
  simp [cube,out]

end LogRank.LineCubeSpan
