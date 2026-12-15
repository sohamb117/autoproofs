import proofs.Antihydra.MahlerQuarter

namespace Antihydra.MahlerSeedIdentity

def digit (p : Bool) : ℕ := if p then 1 else 0

/-- The numerator uses odd digits. It is determined solely by the proposed word. -/
def numerator : List Bool → ℕ
  | [] => 0
  | p::ps => 3^ps.length*digit p + 2*numerator ps

def realizes : List Bool → ℕ → ℕ → Prop
  | [], h, z => h=z
  | p::ps, h, z => h%2=digit p ∧ realizes ps (3*h/2) z

private theorem odd_three (n : ℕ) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ,Nat.mul_mod,ih]

/-- A proposed terminal height and word certify the entire deterministic
    itinerary by one exact integer equality, in both directions. -/
theorem identity_iff (ps : List Bool) (h z : ℕ) :
    realizes ps h z ↔ 3^ps.length*h=2^ps.length*z+numerator ps := by
  induction ps generalizing h with
  | nil => simp [realizes,numerator]
  | cons p ps ih =>
    rw [realizes,ih,numerator,List.length_cons,pow_succ,pow_succ]
    have eq (k t : ℕ) : (3^k*t)%2=t%2 := by rw [Nat.mul_mod,odd_three]; simp
    have d : (digit p)%2=digit p := by cases p <;> decide
    have q := Nat.mod_add_div (3*h) 2
    have two : 3*h%2=h%2 := by omega
    constructor
    · rintro ⟨hp,tail⟩
      rw [two,hp] at q
      nlinarith only [tail,congrArg (fun t : ℕ => 3^ps.length*t) q]
    · intro whole
      have wo : 3^ps.length*(3*h)=3^ps.length*digit p+2*(2^ps.length*z+numerator ps) := by
        nlinarith only [whole]
      have par := congrArg (fun t : ℕ => t%2) wo
      change (3^ps.length*(3*h))%2=(3^ps.length*digit p+2*(2^ps.length*z+numerator ps))%2 at par
      rw [eq,Nat.add_mul_mod_self_left,eq,two,d] at par
      rw [two,par] at q
      exact ⟨par,by nlinarith only [wo,congrArg (fun t : ℕ => 3^ps.length*t) q]⟩

/-- The independent verifier can rebuild the same numerator in a balanced tree. -/
theorem append (ps qs : List Bool) : numerator (ps++qs) =
    3^qs.length*numerator ps+2^ps.length*numerator qs := by
  induction ps with
  | nil => simp [numerator]
  | cons p ps ih =>
    simp only [List.cons_append,numerator,List.length_append,List.length_cons,ih,pow_add,pow_succ]
    ring

#print axioms identity_iff
#print axioms append

end Antihydra.MahlerSeedIdentity
