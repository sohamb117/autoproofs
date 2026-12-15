import proofs.Antihydra.AcceleratedFoldDecode
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

namespace Antihydra.AcceleratedFoldDigits

open Finset AcceleratedFold AcceleratedFoldReduce

def Normalized {d : ℕ} (f : Fin d → ℕ) : Prop :=
  (∀ i, f i ≤ 2) ∧ ∃ i, f i=0

private theorem mod_pos {d : ℕ} (hd : 0<d) : 0<modulus d := by
  apply Nat.sub_pos_of_lt
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- The all-ones vector has weight exactly one modulus. -/
theorem weight_sum (d : ℕ) : (∑ i : Fin d, weight d i.val) = modulus d := by
  have same (k : ℕ) : (∑ i : Fin k, weight k i.val)+2^k = 3^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step (i : Fin k) : weight (k+1) i.castSucc.val = 3*weight k i.val := by
        have h := i.isLt
        change 2^i.val*3^(k+1-1-i.val)=3*(2^i.val*3^(k-1-i.val))
        rw [show k+1-1-i.val=k-1-i.val+1 by omega,pow_succ]
        ring
      rw [Fin.sum_univ_castSucc]
      simp only [step,←mul_sum,Fin.val_last]
      change 3*(∑ i : Fin k, weight k i.val)+2^k*3^(k+1-1-k)+2^(k+1)=3^(k+1)
      simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one,pow_succ]
      omega
  unfold modulus
  have := same d
  omega

theorem stable_bound {d : ℕ} (f : Fin d → ℕ) (hf : ∀i, f i≤2) : value f ≤ 2*modulus d := by
  rw [←weight_sum, mul_sum]
  exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hf i))

/-- Subtracting a common minimum gives a zero coordinate and preserves
    the residue, because the all-ones vector represents zero. -/
theorem normalize {d : ℕ} (hd : 0<d) (f : Fin d → ℕ) (hf : ∀ i, f i≤2) :
    ∃ g : Fin d → ℕ, Normalized g ∧ Nat.ModEq (modulus d) (value g) (value f) ∧ total g ≤ total f := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨j,_,small⟩ := exists_min_image (univ : Finset (Fin d)) f univ_nonempty
  let g (i : Fin d) := f i-f j
  have eq (i : Fin d) : f i=g i+f j := by
    have h := small i (mem_univ i)
    dsimp [g]
    omega
  have split : value f=value g+f j*modulus d := by
    unfold value
    rw [←weight_sum, mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [eq i, Nat.add_mul]
  refine ⟨g,⟨fun i => (Nat.sub_le ..).trans (hf i),j,Nat.sub_self _⟩,?_,?_⟩
  · rw [split]
    simp [Nat.ModEq]
  · exact sum_le_sum (fun i _ => Nat.sub_le ..)

private theorem represents {d : ℕ} (hd : 0<d) (R : ℕ) :
    ∃ f : Fin d → ℕ, Nat.ModEq (modulus d) (value f) R := by
  let Q := modulus d
  have qpos : 0<Q := mod_pos hd
  let scale (n : Fin Q) : Fin Q := ⟨(3^d*n.val)%Q,Nat.mod_lt _ qpos⟩
  have cop : Nat.Coprime Q (3^d) :=
    (Nat.coprime_self_sub_left (Nat.pow_le_pow_left (by decide) d : 2^d ≤ 3^d)).mpr
      (((by decide : Nat.Coprime 2 3).pow_left d).pow_right d)
  have inj : Function.Injective scale := by
    intro a b h
    have mod : Nat.ModEq Q (3^d*a.val) (3^d*b.val) := congrArg Fin.val h
    have same := mod.cancel_left_of_coprime cop.gcd_eq_one
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using same
  obtain ⟨n,nt⟩ := (Finite.injective_iff_surjective.mp inj) ⟨R%Q,Nat.mod_lt _ qpos⟩
  let j : Fin d := ⟨0,hd⟩
  let f (i : Fin d) := if i=j then 3*n.val else 0
  have scaleVal : value f=3^d*n.val := by
    simp only [value,f,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    dsimp [weight,j]
    have pow : 3^(d-1)*3 = 3^d := by rw [←pow_succ,show d-1+1=d by omega]
    calc _ = (3^(d-1)*3)*n.val := by ring
         _ = _ := by rw [pow]
  exact ⟨f,scaleVal ▸ (show Nat.ModEq Q (3^d*n.val) R from congrArg Fin.val nt)⟩

theorem exists_normalized {d : ℕ} (hd : 0<d) (R : ℕ) :
    ∃ f : Fin d → ℕ, Normalized f ∧ Nat.ModEq (modulus d) (value f) R := by
  obtain ⟨f,hf⟩ := represents hd R
  obtain ⟨g,hg,rg,_⟩ := stabilize hd f
  obtain ⟨h,hh,rh,_⟩ := normalize hd g hg
  exact ⟨h,hh,rh.trans (rg.symm.trans hf)⟩

private abbrev Positive (d : ℕ) := {f : Fin d → Fin 3 // ∀i, 0 < (f i).val}
private abbrev HasZero (d : ℕ) := {f : Fin d → Fin 3 // ¬∀i, 0 < (f i).val}

private def positiveEquiv (d : ℕ) : Positive d ≃ (Fin d → Fin 2) where
  toFun f i := ⟨(f.val i).val-1, by have := (f.val i).isLt; omega⟩
  invFun f := ⟨fun i => (f i).succ,fun i => Nat.zero_lt_succ _⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (f.val i).val-1+1=(f.val i).val
    have := f.property i
    omega
  right_inv f := by
    funext i
    apply Fin.ext
    simp

private theorem zero_card (d : ℕ) : Fintype.card (HasZero d)=modulus d := by
  rw [Fintype.card_subtype_compl]
  rw [show Fintype.card (Positive d)=Fintype.card (Fin d→Fin 2) from
    Fintype.card_congr (positiveEquiv d)]
  simp [modulus]

private def index {d : ℕ} (hd : 0<d) (f : HasZero d) : Fin (modulus d) :=
  ⟨value (fun i => (f.val i).val)%modulus d,Nat.mod_lt _ (mod_pos hd)⟩

private def pack {d : ℕ} {f : Fin d → ℕ} (hf : Normalized f) : HasZero d := by
  refine ⟨fun i => ⟨f i,Nat.lt_succ_of_le (hf.1 i)⟩,?_⟩
  obtain ⟨i,zero⟩ := hf.2
  intro allPos
  have h : 0 < f i := allPos i
  omega

private theorem bijection {d : ℕ} (hd : 0<d) : Function.Bijective (index hd) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [zero_card,Fintype.card_fin]⟩
  intro R
  obtain ⟨f,hf,eq⟩ := exists_normalized hd R.val
  refine ⟨pack hf,Fin.ext ?_⟩
  change value f%modulus d=R.val
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt R.isLt] using eq

/-- Each residue has exactly one stable vector with a zero coordinate. -/
theorem normalized_unique {d : ℕ} (hd : 0<d) {f g : Fin d→ℕ}
    (hf : Normalized f) (hg : Normalized g)
    (eq : Nat.ModEq (modulus d) (value f) (value g)) : f=g := by
  have h : index hd (pack hf)=index hd (pack hg) := Fin.ext eq
  have same := (bijection hd).1 h
  funext i
  exact congrArg (fun u : HasZero d => (u.val i).val) same

/-- The normalized number of events is minimal even before stabilization. -/
theorem normalized_minimal {d : ℕ} (hd : 0<d) {f : Fin d→ℕ} (hf : Normalized f)
    (g : Fin d→ℕ) (eq : Nat.ModEq (modulus d) (value f) (value g)) : total f ≤ total g := by
  obtain ⟨a,stable,ag,small⟩ := stabilize hd g
  obtain ⟨b,hb,ba,smaller⟩ := normalize hd a stable
  rw [normalized_unique hd hf hb (eq.trans (ag.trans ba.symm))]
  exact smaller.trans small

/-- The least number of folded events, computed from three ordinary lifts. -/
abbrev digitSum := AcceleratedFoldDecode.digitSum

theorem digitSum_eq {d : ℕ} (hd : 0<d) {f : Fin d→ℕ} (hf : Normalized f)
    {R : ℕ} (eq : Nat.ModEq (modulus d) (value f) R) : digitSum d R = total f := by
  apply AcceleratedFoldDecode.digitSum_of_minimal hd R f hf.1 eq stable_bound
  intro g _ hg
  exact normalized_minimal hd hf g (eq.trans hg.symm)

theorem digitSum_le {d : ℕ} (hd : 0<d) (g : Fin d→ℕ) {R : ℕ}
    (eq : Nat.ModEq (modulus d) (value g) R) : digitSum d R ≤ total g := by
  obtain ⟨f,hf,rep⟩ := exists_normalized hd R
  rw [digitSum_eq hd hf rep]
  exact normalized_minimal hd hf g (rep.trans eq.symm)

#print axioms normalized_unique
#print axioms digitSum_eq
#print axioms digitSum_le

end Antihydra.AcceleratedFoldDigits
