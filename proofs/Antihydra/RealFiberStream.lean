import proofs.Antihydra.RealFiberCover

namespace Antihydra.RealFiberStream

open RealFiberCover MahlerOrbit AcceleratedTerminalForest

private abbrev Half := {x : ℝ // 0<x ∧ x≤1/2}

private noncomputable def piece (x : Half) : List Bool :=
  Classical.choose (quarter_cover_prefix x.2.1 x.2.2)

private theorem piece_spec (x : Half) :
    0<(piece x).length ∧ (piece x).length≤36 ∧ 4*(piece x).count true≤(piece x).length ∧
    ∃ z : ℝ, 0<z ∧ z≤1/2 ∧ backward (piece x) z=x.val :=
  by
    obtain ⟨h0,h1,h2,_,rest⟩ := Classical.choose_spec (quarter_cover_prefix x.2.1 x.2.2)
    exact ⟨h0,h1,h2,rest⟩

private theorem piece_cap (x : Half) : cap (piece x)=true :=
  (Classical.choose_spec (quarter_cover_prefix x.2.1 x.2.2)).2.2.2.1

private noncomputable def next (x : Half) : Half :=
  let h := (piece_spec x).2.2.2
  ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩

private theorem backward_next (x : Half) : backward (piece x) (next x).val=x.val :=
  (Classical.choose_spec (piece_spec x).2.2.2).2.2

private noncomputable def state (x : Half) : ℕ → Half
  | 0 => x
  | n+1 => next (state x n)

def joinWords (words : ℕ → List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => joinWords words n ++ words n

/-- A single infinite choice of successive words works at all its endpoints. -/
theorem quarter_stream {x : ℝ} (lo : 0<x) (hi : x≤1/2) :
    ∃ (words : ℕ → List Bool) (res : ℕ → ℝ), res 0=x ∧
      (∀ n, 0<res n ∧ res n≤1/2 ∧ 0<(words n).length ∧ (words n).length≤36 ∧
        4*(words n).count true≤(words n).length ∧ backward (words n) (res (n+1))=res n) ∧
      ∀ n, let w := joinWords words n
        n≤w.length ∧ w.length≤36*n ∧ 4*w.count true≤w.length ∧ backward w (res n)=x := by
  let X : Half := ⟨x,lo,hi⟩
  let words (n : ℕ) := piece (state X n)
  let res (n : ℕ) := (state X n).val
  have steps (n : ℕ) : 0<res n ∧ res n≤1/2 ∧ 0<(words n).length ∧ (words n).length≤36 ∧
      4*(words n).count true≤(words n).length ∧ backward (words n) (res (n+1))=res n := by
    have p := piece_spec (state X n)
    exact ⟨(state X n).2.1,(state X n).2.2,p.1,p.2.1,p.2.2.1,backward_next _⟩
  refine ⟨words,res,rfl,steps,?_⟩
  intro n
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,le_rfl,rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    have h := steps n
    simp only [joinWords,List.length_append,List.count_append,backward_append,h.2.2.2.2.2,ih.2.2.2,and_true]
    omega

private theorem join_cap (words : ℕ→List Bool)
    (pieceBound : ∀ i, cap (words i)=true ∧ 4*(words i).count true≤(words i).length)
    (n : ℕ) : 4*(joinWords words n).count true≤(joinWords words n).length ∧
      ∀ k≤(joinWords words n).length, 4*((joinWords words n).take k).count true≤k+16 := by
  induction n with
  | zero => simp [joinWords]
  | succ n ih =>
    let w := joinWords words n
    have limit := pieceBound n
    have old : 4*w.count true≤w.length := ih.1
    change 4*(w++words n).count true≤(w++words n).length ∧ _
    refine ⟨by rw [List.count_append,List.length_append]; omega,?_⟩
    intro k hk
    change 4*((w++words n).take k).count true≤k+16
    rw [List.take_append_eq_append_take]
    by_cases early : k≤w.length
    · rw [Nat.sub_eq_zero_of_le early,List.take_zero,List.append_nil]
      exact ih.2 k early
    · have full : w.take k=w := List.take_of_length_le (by omega)
      rw [full,List.count_append]
      have room : k-w.length≤(words n).length := by
        change k≤(w++words n).length at hk
        rw [List.length_append] at hk
        omega
      have lim := cap_sound limit.1 (k-w.length) room
      omega

/-- Every ordinary prefix of the very same concatenation has quarter
    density up to sixteen units in the inequality 4·ones ≤ length+16. -/
theorem quarter_prefixes {x : ℝ} (lo : 0<x) (hi : x≤1/2) :
    ∃ (words : ℕ→List Bool) (res : ℕ→ℝ), ∀ n,
      let w := joinWords words n
      n≤w.length ∧ 0<res n ∧ res n≤1/2 ∧ backward w (res n)=x ∧
      ∀ k≤w.length, 4*(w.take k).count true≤k+16 := by
  let X : Half := ⟨x,lo,hi⟩
  let words (n : ℕ) := piece (state X n)
  let res (n : ℕ) := (state X n).val
  have budget (t : ℕ) := join_cap words (fun n => ⟨piece_cap (state X n),(piece_spec (state X n)).2.2.1⟩) t
  refine ⟨words,res,fun n => ?_⟩
  dsimp only
  have lengths (j : ℕ) : j≤(joinWords words j).length := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [joinWords,List.length_append]
      have p : 0<(words j).length := (piece_spec (state X j)).1
      omega
  have chain (j : ℕ) : backward (joinWords words j) (res j)=x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [joinWords,backward_append,show backward (words j) (res (j+1))=res j from backward_next _,ih]
  exact ⟨lengths _,(state X n).2.1,(state X n).2.2,chain _,(budget n).2⟩

private theorem ones (j : ℕ) (z : ℝ) :
    (3/2:ℝ)^j*(1-backward (List.replicate j true) z)=1-z := by
  induction j with
  | zero => simp [backward]
  | succ j ih =>
    rw [List.replicate_succ,pow_succ,backward]
    simp only [Bool.toNat_true,Nat.cast_one]
    linarith only [ih]

/-- Some initial ones send any interior real residual into the covered interval. -/
theorem enter {x : ℝ} (lo : 0<x) (hi : x<1) :
    ∃ (j : ℕ) (z : ℝ), 0<z ∧ z≤1/2 ∧ backward (List.replicate j true) z=x := by
  by_cases small : x≤1/2
  · exact ⟨0,x,lo,small,rfl⟩
  have δ : 0<1-x := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(1-x)) (by norm_num : (1:ℝ)<3/2)
  have occurs : ∃ j : ℕ, (1:ℝ)/2≤(3/2:ℝ)^j*(1-x) := by
    have h := (div_lt_iff₀ δ).mp hn
    exact ⟨n,by linarith⟩
  let j := Nat.find occurs
  have low : (1:ℝ)/2≤(3/2:ℝ)^j*(1-x) := Nat.find_spec occurs
  have pos : 0<j := by
    by_contra! bad
    rw [show j=0 by omega,pow_zero,one_mul] at low
    linarith
  have prior := Nat.find_min occurs (show j-1<j by omega)
  have high : (3/2:ℝ)^j*(1-x)<1 := by
    rw [show j=j-1+1 by omega,pow_succ]
    push_neg at prior
    linarith only [prior]
  let z := 1-(3/2:ℝ)^j*(1-x)
  have a := ones j z
  have power : 0<(3/2:ℝ)^j := by positivity
  refine ⟨j,z,by dsimp [z]; linarith,by dsimp [z]; linarith,?_⟩
  dsimp [z] at a
  apply mul_left_cancel₀ power.ne'
  linarith only [a]

theorem interior (s : ℕ) : 0<f s ∧ f s<1 := by
  have h := d_bounds s
  rw [fract_eq]
  constructor <;> linarith

/-- After every actual prefix, any finite bank of credit can be used up by
    a real-compatible continuation of the very same exact residual. -/
theorem seed_real_failure (s C : ℕ) :
    ∃ (w : List Bool) (z : ℝ), 0<z ∧ z<1 ∧ backward w z=f s ∧
      C+3*w.count true<w.length := by
  obtain ⟨j,x,lo,hi,first⟩ := enter (interior s).1 (interior s).2
  obtain ⟨words,res,_,step,joined⟩ := quarter_stream lo hi
  let n := 4*(C+2*j)+1
  let tail := joinWords words n
  have h := joined n
  change n≤tail.length ∧ tail.length≤36*n ∧ 4*tail.count true≤tail.length ∧ backward tail (res n)=x at h
  have good := step n
  refine ⟨List.replicate j true++tail,res n,good.1,by linarith only [good.2.1],?_,?_⟩
  · rw [backward_append,h.2.2.2,first]
  · simp only [List.length_append,List.length_replicate,List.count_append,List.count_replicate_self]
    dsimp [n] at h
    omega

#print axioms quarter_stream
#print axioms quarter_prefixes
#print axioms enter
#print axioms seed_real_failure

end Antihydra.RealFiberStream
