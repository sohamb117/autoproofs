import proofs.Antihydra.AcceleratedFoldDigits

namespace Antihydra.AcceleratedFoldEntropy

open Finset AcceleratedFold AcceleratedFoldReduce AcceleratedFoldDigits

abbrev TritProfile (d : ℕ) := Fin d → Fin 3

private def digits {d : ℕ} (f : TritProfile d) : Fin d → ℕ := fun i => (f i).val

/-- The two finite sets whose sizes are compared. -/
def lowProfiles (d t : ℕ) := univ.filter (fun f : TritProfile d => total (digits f) ≤ t)

def lowResidues (d t : ℕ) := (range (modulus d)).filter (fun R => digitSum d R ≤ t)

private theorem low_normalized {d t : ℕ} (ht : t<d) {f : TritProfile d}
    (hf : f∈lowProfiles d t) : Normalized (digits f) := by
  refine ⟨fun i => Nat.le_of_lt_succ (f i).isLt,?_⟩
  by_contra! h
  have pos (i : Fin d) : 1≤digits f i := Nat.pos_of_ne_zero (h i)
  have bound := sum_le_sum (s:=univ) (g:=digits f) (fun i _ => pos i)
  have hd : d≤total (digits f) := by simpa [total] using bound
  have := (mem_filter.mp hf).2
  omega

/-- Below d every qualifying profile has a zero digit. Its weighted residue
    therefore identifies the whole profile uniquely. -/
theorem exact_card {d t : ℕ} (ht : t<d) :
    (lowResidues d t).card = (lowProfiles d t).card := by
  let code (f : TritProfile d) := value (digits f)%modulus d
  have hd : 0<d := by omega
  have qpos : 0<modulus d := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega))
  have residue (f : TritProfile d) : Nat.ModEq (modulus d) (value (digits f)) (code f) := by
    simp [Nat.ModEq,code]
  have image : (lowProfiles d t).image code = lowResidues d t := by
    ext R
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ qpos),?_⟩
      rw [digitSum_eq hd (low_normalized ht hf) (residue f)]
      exact (mem_filter.mp hf).2
    · intro h
      obtain ⟨inQ,small⟩ := mem_filter.mp h
      obtain ⟨f,hf,eq⟩ := exists_normalized hd R
      let g (i : Fin d) : Fin 3 := ⟨f i,Nat.lt_succ_of_le (hf.1 i)⟩
      refine mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · exact (digitSum_eq hd hf eq) ▸ small
      · simpa only [code,digits,g,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp inQ)] using eq
  rw [←image]
  apply card_image_of_injOn
  intro f hf g hg same
  have eq := normalized_unique hd (low_normalized ht hf) (low_normalized ht hg) same
  funext i
  exact Fin.ext (congrFun eq i)

private def mass {d : ℕ} (f : TritProfile d) : ℕ := ∏ i, 2^(2-(f i).val)

private theorem mass_eq {d : ℕ} (f : TritProfile d) :
    mass f = 2^(2*d-total (digits f)) := by
  unfold mass
  rw [prod_pow_eq_pow_sum]
  apply congrArg (fun n : ℕ => 2^n)
  have add : (∑ i,(2-(f i).val)) + total (digits f)=2*d := by
    unfold total digits
    rw [←sum_add_distrib]
    have h (i : Fin d) : 2-(f i).val+(f i).val=2 := Nat.sub_add_cancel (Nat.le_of_lt_succ (f i).isLt)
    simp [h,Nat.mul_comm]
  omega

private theorem total_mass (d : ℕ) : (∑ f : TritProfile d, mass f)=7^d := by
  have one : (∑ a : Fin 3, (2:ℕ)^(2-a.val))=7 := by decide
  unfold mass
  rw [←Fintype.prod_sum (fun (_ : Fin d) (a : Fin 3) => (2:ℕ)^(2-a.val))]
  simp [one]

/-- The weight assigned to a profile is the product of 4, 2, 1 for the
    digits 0, 1, 2, respectively. Every profile of sum at most t carries
    weight at least 2^(2d−t). -/
theorem weighted_bound {d t : ℕ} (ht : t<d) :
    (lowResidues d t).card * 2^(2*d-t) ≤ 7^d := by
  rw [exact_card ht,←total_mass]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=lowProfiles d t) (fun f => Nat.zero_le (mass f)))
  apply (lowProfiles d t).card_nsmul_le_sum mass
  intro f hf
  rw [mass_eq]
  apply Nat.pow_le_pow_right (by decide)
  have := (mem_filter.mp hf).2
  omega

/-- A normalized integer bound on the fraction of all folded classes with
    digit sum at most floor(2d/3). Its cubed fraction is at most
    27 times (343/432)^d. -/
theorem two_thirds_sparse {d : ℕ} (hd : 0<d) :
    (lowResidues d (2*d/3)).card^3 * 432^d ≤ 27*(modulus d)^3 * 343^d := by
  let b := (lowResidues d (2*d/3)).card
  let e := 2*d-2*d/3
  have hb : b*2^e≤7^d := weighted_bound (by omega)
  have cube := Nat.pow_le_pow_left hb 3
  have power : (16:ℕ)^d≤(2^e)^3 := by
    calc (16:ℕ)^d = 2^(4*d) := by rw [pow_mul]; rfl
         _ ≤ 2^(e*3) := Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
         _ = (2^e)^3 := pow_mul _ _ _
  have small : b^3*16^d≤343^d := by
    calc b^3*16^d ≤ b^3*(2^e)^3 := Nat.mul_le_mul_left _ power
         _ = (b*2^e)^3 := (mul_pow _ _ _).symm
         _ ≤ (7^d)^3 := cube
         _ = 343^d := by rw [←pow_mul,Nat.mul_comm, pow_mul]; rfl
  have Q : 3^d≤3*modulus d := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    have h := Nat.pow_le_pow_left (by decide : 2≤3) j
    unfold modulus
    rw [pow_succ,pow_succ]
    omega
  change b^3*432^d ≤ _
  calc b^3*432^d = (b^3*16^d)*(3^d)^3 := by
         rw [show 432=16*27 by decide, mul_pow,←pow_mul (3:ℕ),Nat.mul_comm d 3,pow_mul]
         ring
       _ ≤ 343^d*(3*modulus d)^3 := Nat.mul_le_mul small (Nat.pow_le_pow_left Q _)
       _ = _ := by ring

#print axioms exact_card
#print axioms weighted_bound
#print axioms two_thirds_sparse

end Antihydra.AcceleratedFoldEntropy
