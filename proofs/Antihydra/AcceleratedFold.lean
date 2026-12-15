import proofs.Antihydra.AcceleratedForest
import Mathlib.Algebra.BigOperators.Fin

namespace Antihydra.AcceleratedFold

open Finset

/-- Coefficient of a one at time t in a block of L ordinary rounds. -/
def weight (L t : ℕ) : ℕ := 2^t*3^(L-1-t)

def modulus (d : ℕ) : ℕ := 3^d-2^d

private theorem period {L t d : ℕ} (h : t+d<L) :
    Nat.ModEq (modulus d) (weight L (t+d)) (weight L t) := by
  have eq : Nat.ModEq (modulus d) (2^d) (3^d) :=
    (Nat.modEq_sub (Nat.pow_le_pow_left (by decide) d : 2^d≤3^d)).symm
  have ex : L-1-t = d+(L-1-(t+d)) := by omega
  unfold weight
  conv_rhs => rw [ex,pow_add]
  rw [pow_add]
  simpa only [Nat.mul_assoc] using
    (eq.mul_left (2^t)).mul_right (3^(L-1-(t+d)))

/-- The full ordinary-time coefficient depends only on the time modulo d
    after reduction modulo 3^d−2^d. -/
theorem weight_fold {L d : ℕ} (hd : 0<d) (t : ℕ) (ht : t<L) :
    Nat.ModEq (modulus d) (weight L t) (weight L (t%d)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t<d
    · rw [Nat.mod_eq_of_lt small]
    · let u := t-d
      have eq : u+d=t := by dsimp [u]; omega
      have h₁ := period (L:=L) (t:=u) (d:=d) (by omega)
      rw [eq] at h₁
      rw [Nat.mod_eq_sub_mod (by omega : d≤t)]
      exact h₁.trans (ih u (by omega) (by omega))

private theorem weight_anti {L a b : ℕ} (hab : a≤b) (hb : b<L) : weight L b ≤ weight L a := by
  let k := b-a
  have eq : a+k=b := by dsimp [k]; omega
  have ex : L-1-a=k+(L-1-b) := by omega
  have h := Nat.mul_le_mul_right (3^(L-1-b))
    (Nat.mul_le_mul_left (2^a) (Nat.pow_le_pow_left (by decide) k : 2^k ≤ 3^k))
  unfold weight
  calc 2^b*3^(L-1-b) = (2^a*2^k)*3^(L-1-b) := by rw [←pow_add,eq]
       _ ≤ (2^a*3^k)*3^(L-1-b) := h
       _ = 2^a*3^(L-1-a) := by rw [Nat.mul_assoc,←pow_add,←ex]

/-- Earlier positions give zero modulo 3^m; the suffix contributes its
    actual weight. -/
def suffix (L m t : ℕ) : ℕ := if L-m ≤ t then weight L t else 0

private theorem weight_suffix {L m t : ℕ} :
    Nat.ModEq (3^m) (weight L t) (suffix L m t) := by
  by_cases late : L-m≤t
  · rw [suffix,if_pos late]
  · simp only [suffix,if_neg late]
    apply Nat.modEq_zero_iff_dvd.mpr
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : m≤L-1-t)) _

private def options (L d m a b : ℕ) : Finset (ℕ×ℕ) :=
  (Icc a b).image (fun t => (weight L (t%d)%modulus d, suffix L m t%3^m))

/-- The finite image stores two residues of a sum. Equal possibilities
    merge at every step, before the next slot is added. -/
def profiles (D L d m : ℕ) : ℕ → Finset (ℕ×ℕ)
  | 0 => {(0,0)}
  | r+1 => (profiles D L d m r).biUnion fun p =>
      (options L d m r (D+3*r)).image fun q =>
        ((p.1+q.1)%modulus d, (p.2+q.2)%3^m)

private theorem in_profiles {D L d m r : ℕ} (hd : 0<d) (f : Fin r → ℕ)
    (lt : ∀ i, f i<L) (slot : ∀ i, i.val≤f i ∧ f i≤D+3*i.val) :
    ((∑ i, weight L (f i))%modulus d, (∑ i, weight L (f i))%3^m) ∈ profiles D L d m r := by
  induction r with
  | zero => simp [profiles]
  | succ r ih =>
    let g (i : Fin r) := f i.castSucc
    let t := f (Fin.last r)
    have ok := ih g (fun i => lt i.castSucc) (fun i => slot i.castSucc)
    have oq : (weight L t%modulus d,weight L t%3^m) ∈ options L d m r (D+3*r) := by
      apply mem_image.mpr
      refine ⟨t,mem_Icc.mpr (slot (Fin.last r)),?_⟩
      exact Prod.ext (weight_fold hd t (lt _)).symm (weight_suffix (L:=L) (m:=m) (t:=t)).symm
    rw [profiles,mem_biUnion]
    refine ⟨_,ok,mem_image.mpr ⟨_,oq,?_⟩⟩
    simp only [Fin.sum_univ_castSucc,g,t,←Nat.add_mod]

def lowPayload (D L r : ℕ) := ∑ i : Fin r, weight L (D+3*i.val)
def highPayload (L r : ℕ) := ∑ i : Fin r, weight L i.val

/-- A local certificate checks both inclusive integer bounds on the
    endpoint, then discards every retained folded/suffix profile there. -/
def clears (D y r d m lo hi : ℕ) : Bool :=
  let L := D+3*r+1
  decide (0<d ∧ 2^L*(lo-1)<3^L*y+lowPayload D L r ∧
    3^L*y+highPayload L r<2^L*(hi+1) ∧
    ∀ z ∈ Icc lo hi, ∀ p ∈ profiles D L d m r,
      (2^L*z)%modulus d ≠ (3^L*y+p.1)%modulus d ∨
      (2^L*z)%3^m ≠ (3^L*y+p.2)%3^m)

private theorem sound {D y r d m lo hi : ℕ} (cert : clears D y r d m lo hi)
    (f : Fin r → ℕ) (slot : ∀ i, i.val≤f i ∧ f i≤D+3*i.val) (z : ℕ) :
    2^(D+3*r+1)*z ≠ 3^(D+3*r+1)*y + ∑ i, weight (D+3*r+1) (f i) := by
  let L := D+3*r+1
  change 2^L*z ≠ 3^L*y+∑ i, weight L (f i)
  have deadline (i : Fin r) : D+3*i.val<L := by dsimp [L]; have := i.isLt; omega
  have hlt (i : Fin r) : f i<L := (slot i).2.trans_lt (deadline i)
  have lower : lowPayload D L r ≤ ∑ i, weight L (f i) :=
    sum_le_sum (fun i _ => weight_anti (slot i).2 (deadline i))
  have upper : (∑ i, weight L (f i)) ≤ highPayload L r :=
    sum_le_sum (fun i _ => weight_anti (slot i).1 (hlt i))
  rw [clears,decide_eq_true_eq] at cert
  obtain ⟨hd,bot,top,forbidden⟩ := cert
  change 2^L*(lo-1)<3^L*y+lowPayload D L r at bot
  change 3^L*y+highPayload L r<2^L*(hi+1) at top
  intro heq
  have hz : z∈Icc lo hi := by
    apply mem_Icc.mpr
    constructor
    · by_contra! ne
      have h := Nat.mul_le_mul_left (2^L) (by omega : z≤lo-1)
      omega
    · by_contra! ne
      have h := Nat.mul_le_mul_left (2^L) (by omega : hi+1≤z)
      omega
  obtain broken | broken := forbidden z hz _ (in_profiles hd f hlt slot)
  · exact broken (by rw [heq,Nat.add_mod_mod])
  · exact broken (by rw [heq,Nat.add_mod_mod])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem tables :
    clears 5 39 0 1 0 445 444 ∧ clears 5 39 1 4 0 1501 1512 ∧
    clears 5 39 2 3 3 5068 5132 ∧ clears 5 39 3 2 6 17105 17386 := by decide +kernel

#print axioms weight_fold
#print axioms tables

/-- Any successful computation excludes the corresponding full family
    of first-failure words. -/
theorem excludes {D y r d m lo hi : ℕ} (cert : clears D y r d m lo hi) :
    AcceleratedForest.Excluded D y r := by
  intro P z
  apply sound cert (fun i => (P.times i).val)
  intro i
  exact ⟨P.earliest i,P.deadline i⟩

/-- Four residue computations at the anchor exclude every possible first
    failure through round 21, forcing four new even heights. -/
theorem seed_block : ¬haltedBy 21 8 ∧ evens 4 + 4 ≤ evens 21 := by
  apply AcceleratedForest.seed_block
  intro r hr
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact excludes tables.1
  · exact excludes tables.2.1
  · exact excludes tables.2.2.1
  · exact excludes tables.2.2.2

#print axioms excludes
#print axioms seed_block

end Antihydra.AcceleratedFold
