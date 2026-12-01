import proofs.LogRank.IntegerRankReduction
import proofs.LogRank.FieldRankGadgets
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.Field.ZMod

/-! For any requested prime characteristic p, a Boolean matrix has a
half-density row slab that loses at least half its rank exactly in
characteristic p. The other characteristics keep the entire parent rank. -/

namespace LogRank.DenseArbitraryPrimeWitness

open Matrix FieldRankGadgets FieldIndependent
open scoped Kronecker

/-- Factor a finite matrix through a space of dimension equal to its rank. -/
theorem factor {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] (A : Matrix X Y K) :
    ∃ L : Matrix X (Fin A.rank) K, ∃ U : Matrix (Fin A.rank) Y K, L*U=A := by
  classical
  let V := Submodule.span K (Set.range A.row)
  let b := Module.finBasisOfFinrankEq K V A.rank_eq_finrank_span_row.symm
  let v (x : X) : V := ⟨A.row x, Submodule.subset_span ⟨x,rfl⟩⟩
  let L : Matrix X (Fin A.rank) K := fun x i ↦ b.equivFun (v x) i
  let U : Matrix (Fin A.rank) Y K := fun i y ↦ (b i : Y → K) y
  refine ⟨L,U,?_⟩
  ext x y
  have at_y := congrArg (fun a : V ↦ a.val y) (b.sum_equivFun (v x))
  simpa only [L,U,Matrix.mul_apply,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using at_y

/-- Full minors give the lower bound. Rank factorizations give the matching
upper bound over the same field. -/
theorem rank_kronecker {X Y S T K : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype T] [Field K]
    (A : Matrix X Y K) (B : Matrix S T K) : (A ⊗ₖ B).rank=A.rank*B.rank := by
  classical
  obtain ⟨L,U,LU⟩ := factor A
  obtain ⟨G,V,GV⟩ := factor B
  have rep : A ⊗ₖ B = (L ⊗ₖ G)*(U ⊗ₖ V) := by rw [← Matrix.mul_kronecker_mul,LU,GV]
  have upper := (Matrix.rank_mul_le_left (L ⊗ₖ G) (U ⊗ₖ V)).trans (Matrix.rank_le_card_width _)
  rw [← rep,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at upper
  obtain ⟨x,y,detA⟩ := IntegerRankReduction.full_minor A
  obtain ⟨s,t,detB⟩ := IntegerRankReduction.full_minor B
  let M := A.submatrix x y ⊗ₖ B.submatrix s t
  have detM : M.det ≠ 0 := by
    rw [show M.det = _ from Matrix.det_kronecker _ _]
    exact mul_ne_zero (pow_ne_zero _ detA) (pow_ne_zero _ detB)
  have full := Matrix.rank_of_isUnit M (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr detM))
  have lower : M.rank ≤ (A ⊗ₖ B).rank := IntegerRankReduction.submatrix_le (A ⊗ₖ B) (Prod.map x s) (Prod.map y t)
  rw [full,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at lower
  exact le_antisymm upper lower

def Word (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Fin n × Word n k

instance wordFintype (n k : ℕ) : Fintype (Word n k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih => exact inferInstanceAs (Fintype (Fin n × Word n k))

instance wordDecidableEq (n k : ℕ) : DecidableEq (Word n k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ k ih => exact inferInstanceAs (DecidableEq (Fin n × Word n k))

private theorem word_card (n k : ℕ) : Fintype.card (Word n k) = n^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Fin n × Word n k) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ,mul_comm]

/-- Tensor powers of the Boolean matrix J-I on p+1 symbols. -/
def tensor (K : Type*) [Ring K] (p : ℕ) : (k : ℕ) → Matrix (Word (p+1) k) (Word (p+1) k) K
  | 0 => 1
  | k+1 => clique K p ⊗ₖ tensor K p k

theorem tensor_rank (K : Type*) [Field K] (p k : ℕ) [DecidableEq K] :
    (tensor K p k).rank = (if (p:K)=0 then p else p+1)^k := by
  induction k with
  | zero => rw [tensor,Matrix.rank_one,word_card,pow_zero,pow_zero]
  | succ k ih => rw [tensor,rank_kronecker,clique_rank,ih,pow_succ,mul_comm]

private theorem cast_tensor (K : Type*) [Field K] (p k : ℕ) :
    (tensor ℤ p k).map (Int.castRingHom K) = tensor K p k := by
  induction k with
  | zero => ext x y; simp [tensor,Matrix.map_apply,Matrix.one_apply]
  | succ k ih =>
    ext ⟨i,x⟩ ⟨j,y⟩
    have e := congrFun (congrFun ih x) y
    by_cases eqn : i=j <;> simp_all [tensor,clique,Matrix.map_apply,Matrix.one_apply]

private theorem tensor_binary (p k : ℕ) : Binary (tensor ℤ p k) := by
  induction k with
  | zero => intro x y; by_cases e : x=y <;> simp [tensor,Matrix.one_apply,e]
  | succ k ih =>
    rintro ⟨i,x⟩ ⟨j,y⟩
    rcases ih x y with h|h <;> by_cases eqn : i=j <;> simp [tensor,clique,Matrix.one_apply,eqn,h]

abbrev Labels (p : ℕ) := Word (p+1) p

/-- The identity on the lower half fixes the global rank in every field. -/
def stacked (p : ℕ) : Matrix (Labels p ⊕ Labels p) (Labels p) ℤ := fromRows (tensor ℤ p p) 1

theorem stacked_binary (p : ℕ) : Binary (stacked p) := by
  rintro (x|x) y
  · exact tensor_binary p p x y
  · by_cases h : x=y <;> simp [stacked,Matrix.one_apply,h]

theorem parent_rank (K : Type*) [Field K] (p : ℕ) : ((stacked p).map (Int.castRingHom K)).rank=(p+1)^p := by
  let M := (stacked p).map (Int.castRingHom K)
  have eye : M.submatrix Sum.inr id = 1 := by
    ext x y; by_cases h : x=y <;> simp [M,stacked,Matrix.submatrix,Matrix.map_apply,Matrix.one_apply,h]
  have lower := IntegerRankReduction.submatrix_le M Sum.inr id
  rw [eye,Matrix.rank_one] at lower
  exact (le_antisymm M.rank_le_card_width lower).trans (word_card ..)

theorem upper_rank (K : Type*) [Field K] [DecidableEq K] (p : ℕ) :
    (((stacked p).map (Int.castRingHom K)).submatrix Sum.inl id).rank=(if (p:K)=0 then p else p+1)^p := by
  change ((tensor ℤ p p).map (Int.castRingHom K)).rank=_
  rw [cast_tensor,tensor_rank]

theorem power_half (p : ℕ) (hp : 0<p) : 2*p^p ≤ (p+1)^p := by
  have grow (k : ℕ) : (p+k)*p^k ≤ p*(p+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have boost : (p+(k+1))*p ≤ (p+k)*(p+1) := by nlinarith
      calc (p+(k+1))*p^(k+1) = ((p+(k+1))*p)*p^k := by ring
           _ ≤ ((p+k)*(p+1))*p^k := Nat.mul_le_mul_right _ boost
           _ = ((p+k)*p^k)*(p+1) := by ring
           _ ≤ (p*(p+1)^k)*(p+1) := Nat.mul_le_mul_right _ ih
           _ = p*(p+1)^(k+1) := by ring
  have at_p := grow p
  have scaled : p*(2*p^p) ≤ p*(p+1)^p := by simpa only [← two_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using at_p
  exact Nat.le_of_mul_le_mul_left scaled hp

/-- A designated half-density slab has a large rank drop in exactly one
prime characteristic. Its real rank equals the rank of the entire matrix. -/
theorem unique_characteristic (p : ℕ) (hp : p.Prime) :
    Binary (stacked p) ∧
    2*Fintype.card (Labels p) = Fintype.card (Labels p ⊕ Labels p) ∧
    (∀ (K : Type*) [Field K], ((stacked p).map (Int.castRingHom K)).rank=(p+1)^p) ∧
    (((stacked p).map (Int.castRingHom ℝ)).submatrix Sum.inl id).rank=(p+1)^p ∧
    (∀ q, q.Prime →
      (((stacked p).map (Int.castRingHom (ZMod q))).submatrix Sum.inl id).rank=(if q=p then p else p+1)^p) ∧
    2*p^p ≤ (p+1)^p := by
  refine ⟨stacked_binary p,by simp [two_mul,Fintype.card_sum],fun K _ ↦ parent_rank K p,?_,?_,power_half p hp.pos⟩
  · simpa [Nat.cast_ne_zero.mpr hp.ne_zero] using upper_rank ℝ p
  · intro q hq
    letI : Fact q.Prime := ⟨hq⟩
    have eqn : (p : ZMod q)=0 ↔ q=p := (CharP.cast_eq_zero_iff (ZMod q) q p).trans (Nat.prime_dvd_prime_iff_eq hq hp)
    simpa only [eqn] using upper_rank (ZMod q) p

/-- Any preselected finite catalogue misses a designated rank-halving slab. -/
theorem misses_catalogue (E : Finset ℕ) : ∃ p, p.Prime ∧ p ∉ E ∧
    (∀ q ∈ E, q.Prime → (((stacked p).map (Int.castRingHom (ZMod q))).submatrix Sum.inl id).rank=(p+1)^p) ∧
    2*(((stacked p).map (Int.castRingHom (ZMod p))).submatrix Sum.inl id).rank ≤ (p+1)^p := by
  obtain ⟨p,gt,prime⟩ := Nat.exists_infinite_primes (E.sup id+1)
  have absent : p ∉ E := by intro h; have := Finset.le_sup (f:=id) h; change p ≤ E.sup id at this; omega
  have hr := (unique_characteristic.{0} p prime).2.2.2.2.1
  refine ⟨p,prime,absent,fun q hq qp ↦ by simpa [show q ≠ p from fun eqn ↦ absent (eqn ▸ hq)] using hr q qp,?_⟩
  rw [hr p prime,if_pos rfl]
  exact power_half p prime.pos

end LogRank.DenseArbitraryPrimeWitness
