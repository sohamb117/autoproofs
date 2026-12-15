import proofs.Antihydra.PolynomialInvariant

namespace Antihydra.ClockedWidthBarrier

open private split_twos tune exponential_height upper_credit power_domination from
  proofs.Antihydra.PolynomialInvariant

/-- Total forward closure for the arithmetic recurrence, including at negative credit. -/
def Closed (I : ℕ → ℕ → ℤ → Prop) : Prop := ∀ n x c, I n x c →
  I (n+1) (3*x/2) (c+if x%2=0 then 2 else -1)

/-- The weakest exclusion used is the all-odd cylinder at the one
specified queue width. Any larger excluded set gives the same obstruction. -/
def Excludes (I : ℕ → ℕ → ℤ → Prop) (w : ℕ) : Prop := ∀ n x,
  I n x ((w:ℤ)-1) → ¬ 2^w ∣ x-1

private theorem iterate {I : ℕ → ℕ → ℤ → Prop} (closed : Closed I)
    {n x c} (hi : I n x c) (k : ℕ) :
    I (n+k) (height k x) (c+credit k x) := by
  induction k with
  | zero => simpa [height,credit] using hi
  | succ k ih =>
    have h := closed (n+k) (height k x) (c+credit k x) ih
    simpa only [Nat.add_succ,height,credit,Int.add_assoc] using h

private def OddRay (I : ℕ → ℕ → ℤ → Prop) (c : ℤ) : Prop :=
  ∃ n a g : ℕ, 0<a ∧ g%2=1 ∧ ∀ t : ℕ, I n (a+g*t) c

/-- Restrict to either parity subray. Its image still has odd stride. -/
private theorem advance {I : ℕ → ℕ → ℤ → Prop} {c : ℤ} (closed : Closed I)
    (ray : OddRay I c) {b : ℕ} (hb : b<2) :
    OddRay I (c+if b=0 then 2 else -1) := by
  obtain ⟨n,a,g,ap,odd,row⟩ := ray
  have pick : ∃ r : ℕ, (a+g*r)%2=b := by
    by_cases eq : a%2=b
    · exact ⟨0,by simpa using eq⟩
    · exact ⟨1,by simp only [Nat.mul_one];omega⟩
  obtain ⟨r,pr⟩ := pick
  refine ⟨n+1,3*(a+g*r)/2,3*g,by omega,by omega,?_⟩
  intro t
  have selected := closed n (a+g*(r+2*t)) c (row _)
  have shape : a+g*(r+2*t)=a+g*r+2*(g*t) := by ring
  have next : 3*(a+g*r+2*(g*t))/2=3*(a+g*r)/2+3*g*t := by
    rw [show 3*(a+g*r+2*(g*t))=3*(a+g*r)+2*(3*g*t) by ring]
    omega
  rw [shape, Nat.add_mul_mod_self_left,pr,next] at selected
  exact selected

private theorem target {I : ℕ → ℕ → ℤ → Prop} (closed : Closed I)
    {c : ℤ} (ray : OddRay I c) (level : ℤ) : OddRay I level := by
  have up {b : ℤ} (r : OddRay I b) : OddRay I (b+1) := by
    have h := advance closed r (b:=0) (by decide)
    have hh := advance closed h (b:=1) (by decide)
    convert hh using 1
    simp
    omega
  have down {b : ℤ} (r : OddRay I b) : OddRay I (b-1) := by
    simpa using advance closed r (b:=1) (by decide)
  by_cases lo : c≤level
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, level=c+k := ⟨(level-c).toNat,by omega⟩
    rw [hk]
    clear hk
    induction k with
    | zero => simpa using ray
    | succ k ih => simpa only [Nat.cast_succ,←Int.add_assoc] using up ih
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, level=c-k := ⟨(c-level).toNat,by omega⟩
    rw [hk]
    clear hk
    induction k with
    | zero => simpa using ray
    | succ k ih => simpa only [Nat.cast_succ,←Int.sub_sub] using down ih

/-- At every fixed time and signed credit, a complete positive-stride height
ray would force a member at the forbidden width with W all-odd rounds. -/
theorem no_ray {I : ℕ → ℕ → ℤ → Prop} (closed : Closed I) {w : ℕ}
    (excludes : Excludes I w) (n x : ℕ) (c : ℤ) (p : ℕ)
    (hx : 0<x) (hp : 0<p) : ∃ t : ℕ, ¬ I n (x+p*t) c := by
  by_contra! full
  obtain ⟨k,m,rfl,mo⟩ := split_twos p hp
  have pos (j : ℕ) : 0<height j x := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [height];omega
  have ray : OddRay I (c+credit k x) := by
    refine ⟨n+k,height k x,3^k*m,pos _,by simp [Nat.mul_mod,Nat.pow_mod,mo],?_⟩
    intro t
    have carry := iterate closed (full t) k
    rw [Nat.mul_assoc (2^k) m t,(lift k x (m*t)).1,(lift k x (m*t)).2,←Nat.mul_assoc] at carry
    exact carry
  obtain ⟨clock,a,g,apos,odd,row⟩ := target closed ray ((w:ℤ)-1)
  obtain ⟨t,div⟩ := tune (a-1) g w odd
  apply excludes clock (a+g*t) (row t)
  rwa [show a+g*t-1=(a-1)+g*t by omega]

/-- Row periods may vary freely with both the clock and the signed credit. -/
def Rows (I : ℕ → ℕ → ℤ → Prop) (F : ℕ → ℤ → ℕ) : Prop :=
  ∀ n c, ∃ p > 0, ∀ x, F n c<x → ∀ t, I n x c → I n (x+p*t) c

theorem row_bound {I : ℕ → ℕ → ℤ → Prop} {F : ℕ → ℤ → ℕ}
    (closed : Closed I) {w : ℕ} (excludes : Excludes I w) (rows : Rows I F)
    {n x c} (member : I n x c) : x≤F n c := by
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨p,hp,stable⟩ := rows n c
  obtain ⟨t,hole⟩ := no_ray closed excludes n x c p (by omega) hp
  exact hole (stable x high t member)

private theorem absolute_credit (m : ℕ) : (credit (2*m) 8).natAbs≤4*m := by
  have lo := credit_lower 0 (2*m) 8
  have hi := upper_credit (2*m) 8
  simp only [credit,Nat.zero_add,Nat.cast_mul,Nat.cast_ofNat] at lo hi
  omega

/-- Whatever the proposed polynomial cutoff, members of the actual
arithmetical orbit exceed it at arbitrarily late ordinary times. -/
theorem arbitrarily_late (K D T : ℕ) : ∃ n ≥ T,
    K*(n+(credit n 8).natAbs+1)^D<height n 8 := by
  let A := (K*2^D+1)*2^T
  obtain ⟨m,hm⟩ := power_domination A D
  have gap : A≤2^m := (Nat.le_mul_of_pos_right A (by positivity)).trans hm
  have late : T≤m := by
    have tp : 2^T≤A := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (tp.trans gap)
  have ka : K*2^D≤A := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have cr := absolute_credit m
  have cap : 2*m+(credit (2*m) 8).natAbs+1≤2*(4*m+1) := by omega
  have hp := Nat.mul_le_mul_left K (Nat.pow_le_pow_left cap D)
  rw [mul_pow,←Nat.mul_assoc] at hp
  have small := hp.trans ((Nat.mul_le_mul_right _ ka).trans hm)
  have pn := Nat.one_le_pow m 2 (by decide : 0<2)
  have high := exponential_height m
  exact ⟨2*m,by omega,by omega⟩

/-- A clocked certificate of this shape must have an exponentially high cutoff
on the arithmetic seed trajectory even though that trajectory's signed credit
is at most linear in the time. -/
theorem seed_cutoff {I : ℕ → ℕ → ℤ → Prop} {F : ℕ → ℤ → ℕ}
    (seed : I 0 8 0) (closed : Closed I) {w : ℕ} (excludes : Excludes I w)
    (rows : Rows I F) (m : ℕ) :
    (credit (2*m) 8).natAbs≤4*m ∧ 8*2^m≤F (2*m) (credit (2*m) 8) := by
  have member := iterate closed seed (2*m)
  simp only [Nat.zero_add,Int.zero_add] at member
  exact ⟨absolute_credit m,(exponential_height m).trans (row_bound closed excludes rows member)⟩

/-- A fixed exceptional width cannot be excluded by a signed-total clocked
invariant whose height rows are periodic beyond a polynomial in time and
absolute credit. Periods are unrestricted and are only required forwards. -/
theorem no_polynomial {I : ℕ → ℕ → ℤ → Prop} (seed : I 0 8 0)
    (closed : Closed I) {w : ℕ} (excludes : Excludes I w) (K D : ℕ) :
    ¬Rows I (fun n c => K*(n+c.natAbs+1)^D) := by
  intro rows
  obtain ⟨n,_,high⟩ := arbitrarily_late K D 0
  have member := iterate closed seed n
  simp only [Nat.zero_add,Int.zero_add] at member
  exact (not_lt_of_ge (row_bound closed excludes rows member)) high

/-- The obstruction still holds when closure, row periods and the
exceptional-set exclusion are required only after a given genuine
checkpoint. States at earlier times need satisfy no conditions. -/
theorem no_late_polynomial {I : ℕ → ℕ → ℤ → Prop} (T w K D : ℕ)
    (actual : ∀ n, T≤n → I n (height n 8) (credit n 8))
    (step : ∀ n x c, T≤n → I n x c →
      I (n+1) (3*x/2) (c+if x%2=0 then 2 else -1))
    (exclude : ∀ n x, T≤n → I n x ((w:ℤ)-1) → ¬2^w∣x-1) :
    ¬ (∀ n c, T≤n → ∃ p>0, ∀ x, K*(n+c.natAbs+1)^D<x →
        ∀ t, I n x c → I n (x+p*t) c) := by
  intro rows
  let J := fun n x c => T≤n ∧ I n x c
  have cl : Closed J := by
    intro n x c h
    exact ⟨by omega,step n x c h.1 h.2⟩
  have excl : Excludes J w := by
    intro n x h
    exact exclude n x h.1 h.2
  have row : Rows J (fun n c => K*(n+c.natAbs+1)^D) := by
    intro n c
    by_cases late : T≤n
    · obtain ⟨p,hp,rest⟩ := rows n c late
      exact ⟨p,hp,fun x lim t mem => ⟨late,rest x lim t mem.2⟩⟩
    · exact ⟨1,by decide,fun _ _ _ mem => (late mem.1).elim⟩
  obtain ⟨n,late,high⟩ := arbitrarily_late K D T
  exact (not_lt_of_ge (row_bound cl excl row (show J n (height n 8) (credit n 8) from
    ⟨late,actual n late⟩))) high

#print axioms no_late_polynomial
#print axioms arbitrarily_late
#print axioms no_ray
#print axioms seed_cutoff
#print axioms no_polynomial

end Antihydra.ClockedWidthBarrier
