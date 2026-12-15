import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Fin

/-! Degree-d monomial features indexed by multisets of size d. The
multinomial weights expand a power of a dot product, while every ordered
product of coordinates is one of the same symmetric features. -/

namespace LogRank.SymmetricMomentFeatures

open Finset

variable {I R : Type*} {d : ℕ}

/-- The value of a commutative degree-d monomial on a coordinate vector. -/
def feature [CommMonoid R] (a : I → R) (m : Sym I d) : R := (m.val.map a).prod

/-- Clearing the order of a length-d tuple of labels gives its multiset. -/
def word (w : Fin d → I) : Sym I d := ⟨(List.ofFn w : Multiset I),by simp⟩

theorem feature_word [CommMonoid R] (a : I → R) (w : Fin d → I) :
    feature a (word w) = ∏ j, a (w j) := by
  simp only [feature,word,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,Fin.prod_ofFn,Function.comp_apply]

/-- The multinomial coefficient counts the orderings of the same
coordinate multiset. -/
def weight [DecidableEq I] (m : Sym I d) : ℕ := m.val.multinomial

theorem weight_pos [DecidableEq I] (m : Sym I d) : 0 < weight m :=
  Nat.multinomial_pos _ _

/-- The symmetric feature dimension, including degree zero or an empty
coordinate alphabet. -/
theorem index_card (I : Type*) [Fintype I] [DecidableEq I] (d : ℕ) :
    Fintype.card (Sym I d) = (Fintype.card I+d-1).choose d := Sym.card_sym_eq_choose d

/-- The d-th power of a dot product is a multinomially weighted dot
product of the two symmetric feature vectors. -/
theorem dot_pow [CommSemiring R] [Fintype I] [DecidableEq I] (a b : I → R) (d : ℕ) :
    (∑ i, a i*b i)^d = ∑ m : Sym I d, (weight m : R)*feature a m*feature b m := by
  rw [Finset.sum_pow (s:=univ) (fun i ↦ a i*b i) d, sym_univ]
  apply sum_congr rfl
  intro m _
  simp only [weight,feature,Multiset.prod_map_mul,mul_assoc]

end LogRank.SymmetricMomentFeatures
