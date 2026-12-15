import proofs.LogRank.HereditaryXorGrowth

/-! Parameters for the hereditary sumset bound. Extra rows and omitted
codewords are both allowed in the selection. -/

namespace LogRank.HereditaryParameters

open XorCoverProtocol
open scoped Pointwise

abbrev h (m : ℕ) := 2^m
abbrev u (m : ℕ) := (m+1)*h m
abbrev N (m : ℕ) := 2^(8*u m)
abbrev d (m : ℕ) := 2*h m*(8*u m)

private theorem order_le_scale (m : ℕ) : h m ≤ u m :=
  Nat.le_mul_of_pos_left _ (by omega)

private theorem scale_pos (m : ℕ) : 0 < u m := by
  change 0 < (m+1)*2^m
  positivity

private theorem overhead_le (m : ℕ) : d m ≤ 2^(6*u m) := by
  have hu := scale_pos m
  have hu' : u m ≤ 2^(u m) := Nat.lt_two_pow_self.le
  have hh := (order_le_scale m).trans hu'
  have small : 16 ≤ 2^(4*u m) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 4*u m by omega)
  calc d m = 16*(h m*u m) := by unfold d; ring
       _ ≤ 2^(4*u m)*(2^(u m)*2^(u m)) := Nat.mul_le_mul small (Nat.mul_le_mul hh hu')
       _ = 2^(6*u m) := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- There are enough selected indices for 2t disjoint groups, each of
size 2^(6u). The square of the group size also pays for the ambient rows. -/
theorem count_bounds (m T A t : ℕ) (hT : 2^(7*u m) ≤ T+d m) (hA : A ≤ N m+d m)
    (ht : 2*t ≤ h m) :
    2*t*2^(6*u m) ≤ T ∧ 2^(u m)*(A+1) ≤ (2^(6*u m))^2 := by
  have hu := scale_pos m
  have hd := overhead_le m
  constructor
  · have htu := ht.trans (order_le_scale m)
    have room : 2*t+1 ≤ 2^(u m) := by have := Nat.lt_two_pow_self (n := u m); omega
    have cap : (2*t+1)*2^(6*u m) ≤ 2^(7*u m) := by
      calc _ ≤ 2^(u m)*2^(6*u m) := Nat.mul_le_mul_right _ room
           _ = _ := by rw [← pow_add]; congr 1; omega
    rw [Nat.add_mul, Nat.one_mul] at cap
    omega
  · have dN : d m ≤ 2^(8*u m) := hd.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    change A ≤ 2^(8*u m)+d m at hA
    have posN : 0 < 2^(8*u m) := by positivity
    have ha : A+1 ≤ 4*2^(8*u m) := by omega
    calc 2^(u m)*(A+1) ≤ 2^(u m)*(4*2^(8*u m)) := Nat.mul_le_mul_left _ ha
         _ = 2^(u m + (2+8*u m)) := by rw [pow_add, pow_add]; rfl
         _ ≤ 2^(6*u m+6*u m) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
         _ = (2^(6*u m))^2 := by rw [pow_add, pow_two]

/-- Every ambient family satisfying the cardinality and containment assumptions
has doubling ratio at least 2^(ut) at each scale 2t ≤ h. -/
theorem hereditary_growth {I V : Type*} [AddCommMonoid V] [DecidableEq V]
    (m : ℕ) (w : I → V) (hw : ShortSumInjective w (h m)) (T : Finset I) (A : Finset V)
    (ha : T.image w ⊆ A) (t : ℕ) (hT : 2^(7*u m) ≤ T.card+d m)
    (hA : A.card ≤ N m+d m) (ht : 2*t ≤ h m) :
    2^(u m*t) * (t • insert 0 A).card ≤ ((t • insert 0 A)+(t • insert 0 A)).card := by
  obtain ⟨room,budget⟩ := count_bounds m T.card A.card t hT hA ht
  calc 2^(u m*t)*(t • insert 0 A).card ≤ 2^(u m*t)*(A.card+1)^t :=
         Nat.mul_le_mul_left _ (padded_sumset_upper A t)
       _ = (2^(u m)*(A.card+1))^t := by rw [mul_pow, ← pow_mul]
       _ ≤ ((2^(6*u m))^2)^t := Nat.pow_le_pow_left budget t
       _ = (2^(6*u m))^(2*t) := (pow_mul _ 2 t).symm
       _ ≤ _ := hereditary_doubling_lower w hw T A ha t _ ht room

/-- A cover of N input profiles by at most 2^u sets has a member
containing at least 2^(7u) profiles. The sets may overlap. -/
theorem exists_large_cover_member {V J : Type*} [Fintype J]
    (m : ℕ) (A : Finset V) (C : J → Finset V) (hA : N m ≤ A.card)
    (hJ : Fintype.card J ≤ 2^(u m)) (hc : ∀ x ∈ A, ∃ j, x ∈ C j) :
    ∃ j, 2^(7*u m) ≤ (C j).card := by
  classical
  by_contra! few
  have cover : A ⊆ Finset.univ.biUnion C := by
    intro x hx
    obtain ⟨j,hj⟩ := hc x hx
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
  have small : A.card ≤ Fintype.card J * (2^(7*u m)-1) := by
    calc A.card ≤ (Finset.univ.biUnion C).card := Finset.card_le_card cover
         _ ≤ ∑ j, (C j).card := Finset.card_biUnion_le
         _ ≤ ∑ _j : J, (2^(7*u m)-1) := Finset.sum_le_sum (fun j _ ↦ by have := few j; omega)
         _ = _ := by simp
  have pos : 0 < 2^(7*u m) := by positivity
  have impossible : A.card < N m := by
    calc A.card ≤ Fintype.card J * (2^(7*u m)-1) := small
         _ ≤ 2^(u m)*(2^(7*u m)-1) := Nat.mul_le_mul_right _ hJ
         _ < 2^(u m)*2^(7*u m) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
         _ = N m := by unfold N; rw [← pow_add]; congr 1; omega
  exact (not_lt_of_ge hA) impossible

end LogRank.HereditaryParameters
