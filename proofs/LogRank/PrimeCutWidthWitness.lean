import proofs.LogRank.DenseArbitraryPrimeWitness
import proofs.LogRank.SpanOverlapCut

/-! For an arbitrary prime p and amplification N, one fixed row cut of
a binary matrix has span intersection zero in characteristic p and
dimension N in all other characteristics. -/

namespace LogRank.PrimeCutWidthWitness

open Matrix FieldRankGadgets FieldIndependent SpanOverlapCut RankCutProtocol
open scoped Kronecker

private def coordinate (K : Type*) [Zero K] [One K] (p : ℕ) : Matrix Unit (Fin (p+1)) K :=
  fun _ j ↦ if j=0 then 1 else 0

private def base (K : Type*) [Ring K] (p : ℕ) : Matrix (Fin (p+1) ⊕ Unit) (Fin (p+1)) K :=
  fromRows (clique K p) (coordinate K p)

private theorem base_rank (K : Type*) [Field K] (p : ℕ) : (base K p).rank=p+1 := by
  have ker : LinearMap.ker (base K p).mulVecLin=⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v killed
    have top : (clique K p).mulVecLin v=0 := by
      funext i
      exact congrFun killed (Sum.inl i)
    have bottom : v 0=0 := by
      have eqn := congrFun killed (Sum.inr ())
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, base,coordinate,ite_mul] using eqn
    rw [clique_action] at top
    have equal (i : Fin (p+1)) : (∑ j, v j)=v i := sub_eq_zero.mp (congrFun top i)
    funext i
    exact (equal i).symm.trans ((equal 0).trans bottom)
  have dim := (base K p).mulVecLin.finrank_range_add_finrank_ker
  rw [ker,finrank_bot,add_zero,Module.finrank_pi,Fintype.card_fin] at dim
  exact dim

private theorem coordinate_rank (K : Type*) [Field K] (p : ℕ) : (coordinate K p).rank=1 := by
  have eye : (coordinate K p).submatrix id (fun _ : Unit ↦ 0)=(1 : Matrix Unit Unit K) := by
    ext x y; simp [coordinate,Matrix.submatrix,Matrix.one_apply]
  have low := IntegerRankReduction.submatrix_le (coordinate K p) id (fun _ : Unit ↦ 0)
  rw [eye,Matrix.rank_one] at low
  exact le_antisymm ((coordinate K p).rank_le_card_height.trans_eq Fintype.card_unit) (by simpa using low)

abbrev Col (p N : ℕ) := Fin (p+1) × Fin N
abbrev Row (p N : ℕ) := Col p N ⊕ (Unit × Fin N)

/-- Independent copies of the clique rows and a distinguished unit vector. -/
def table (K : Type*) [Ring K] (p N : ℕ) : Matrix (Row p N) (Col p N) K :=
  (base K p ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)).submatrix
    (Equiv.sumProdDistrib (Fin (p+1)) Unit (Fin N)).symm (Equiv.refl _)

def cut (p N : ℕ) : Finset (Row p N) := Finset.univ.map Function.Embedding.inl

private theorem binary_base (p : ℕ) : Binary (base ℤ p) := by
  rintro (i|i) j
  · by_cases h : i=j <;> simp [base,clique,Matrix.one_apply,h]
  · by_cases h : j=0 <;> simp [base,coordinate,h]

theorem binary (p N : ℕ) : Binary (table ℤ p N) := by
  rintro x ⟨j,b⟩
  let v := (Equiv.sumProdDistrib (Fin (p+1)) Unit (Fin N)).symm x
  change base ℤ p v.1 j * (1 : Matrix (Fin N) (Fin N) ℤ) v.2 b = 0 ∨
    base ℤ p v.1 j * (1 : Matrix (Fin N) (Fin N) ℤ) v.2 b = 1
  rcases binary_base p v.1 j with h|h <;> by_cases e : v.2=b <;> simp [h,Matrix.one_apply,e]

private theorem cast_base (K : Type*) [Field K] (p : ℕ) :
    (base ℤ p).map (Int.castRingHom K)=base K p := by
  ext (i|i) j
  · by_cases h : i=j <;> simp [base,clique,Matrix.map_apply,Matrix.one_apply,h]
  · by_cases h : j=0 <;> simp [base,coordinate,Matrix.map_apply,h]

theorem cast_table (K : Type*) [Field K] (p N : ℕ) :
    (table ℤ p N).map (Int.castRingHom K)=table K p N := by
  ext x y
  let v := (Equiv.sumProdDistrib (Fin (p+1)) Unit (Fin N)).symm x
  have eqn : (base ℤ p v.1 y.1 : K) = base K p v.1 y.1 := congrFun (congrFun (cast_base K p) v.1) y.1
  change ((base ℤ p v.1 y.1 * (1 : Matrix (Fin N) (Fin N) ℤ) v.2 y.2 : ℤ) : K) =
    base K p v.1 y.1 * (1 : Matrix (Fin N) (Fin N) K) v.2 y.2
  by_cases h : v.2=y.2 <;> simp [Matrix.one_apply,h,eqn]

private theorem map_rank {A X Y K : Type*} [Fintype A] [Fintype X] [Fintype Y] [Field K]
    (M : Matrix X Y K) (e : A ↪ X) :
    rowRank M (Finset.univ.map e)=(M.submatrix e id).rank := by
  classical
  let S := Finset.univ.map e
  let put (a : A) : S := ⟨e a,Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have onto : Function.Surjective put := by
    intro x
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp x.property
    exact ⟨a,Subtype.ext ha⟩
  let eqv := Equiv.ofBijective put ⟨fun a b h ↦ e.injective (congrArg Subtype.val h),onto⟩
  exact ((sectionMatrix M S Finset.univ).rank_submatrix eqv (allEquiv Y).symm).symm

private theorem complement (p N : ℕ) :
    Finset.univ \ cut p N = Finset.univ.map (Function.Embedding.inr : (Unit × Fin N) ↪ Row p N) := by
  ext (x|x) <;> simp [cut]

/-- The exact two side ranks and the ambient rank on the chosen row cut. -/
theorem cut_ranks (K : Type*) [Field K] [DecidableEq K] (p N : ℕ) :
    let A := (table ℤ p N).map (Int.castRingHom K)
    A.rank=(p+1)*N ∧ rowRank A (cut p N)=(if (p:K)=0 then p else p+1)*N ∧
      rowRank A (Finset.univ \ cut p N)=N := by
  rw [cast_table]
  dsimp only
  constructor
  · rw [table,Matrix.rank_submatrix,DenseArbitraryPrimeWitness.rank_kronecker,base_rank,Matrix.rank_one,Fintype.card_fin]
  constructor
  · rw [cut,map_rank]
    change ((clique K p) ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)).rank=_
    rw [DenseArbitraryPrimeWitness.rank_kronecker,clique_rank,Matrix.rank_one,Fintype.card_fin]
  · rw [complement,map_rank]
    change ((coordinate K p) ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)).rank=_
    rw [DenseArbitraryPrimeWitness.rank_kronecker,coordinate_rank,Matrix.rank_one,Fintype.card_fin,one_mul]

/-- The common row-span dimension on the distinguished cut. -/
noncomputable def overlap (K : Type*) [Field K] (p N : ℕ) : ℕ :=
  let A := (table ℤ p N).map (Int.castRingHom K)
  rowRank A (cut p N) + rowRank A (Finset.univ \ cut p N) - A.rank

theorem overlap_eq (K : Type*) [Field K] [DecidableEq K] (p N : ℕ) :
    overlap K p N=if (p:K)=0 then 0 else N := by
  obtain ⟨all,left,right⟩ := cut_ranks K p N
  unfold overlap
  dsimp only
  rw [all,left,right]
  split_ifs <;> simp only [Nat.add_mul,one_mul] <;> omega

/-- This cut is independent exactly at its specified prime whenever N>0. -/
theorem prime_cut (p N : ℕ) (hp : p.Prime) :
    Binary (table ℤ p N) ∧ overlap ℝ p N=N ∧
      ∀ (q : ℕ) (hq : q.Prime), letI : Fact q.Prime := ⟨hq⟩
        overlap (ZMod q) p N=if q=p then 0 else N := by
  refine ⟨binary p N,by simpa [Nat.cast_ne_zero.mpr hp.ne_zero] using overlap_eq ℝ p N,?_⟩
  intro q hq
  letI : Fact q.Prime := ⟨hq⟩
  have eqn : (p:ZMod q)=0 ↔ q=p := (CharP.cast_eq_zero_iff (ZMod q) q p).trans (Nat.prime_dvd_prime_iff_eq hq hp)
  simpa only [eqn] using overlap_eq (ZMod q) p N

/-- Any finite catalogue can miss an arbitrarily large width gap on a fixed
cut. No minimization over other cuts or decomposition trees is asserted. -/
theorem misses_catalogue (E : Finset ℕ) (N : ℕ) : ∃ p, ∃ hp : p.Prime, p ∉ E ∧
    (letI : Fact p.Prime := ⟨hp⟩; overlap (ZMod p) p N=0) ∧
    (∀ q∈E, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩; overlap (ZMod q) p N=N) := by
  obtain ⟨p,gt,hp⟩ := Nat.exists_infinite_primes (E.sup id+1)
  have absent : p ∉ E := by intro h; have := Finset.le_sup (f:=id) h; change p≤E.sup id at this; omega
  have d := (prime_cut p N hp).2.2
  refine ⟨p,hp,absent,by simpa using d p hp,?_⟩
  intro q hq qp
  simpa [show q≠p from fun h ↦ absent (h ▸ hq)] using d q qp

end LogRank.PrimeCutWidthWitness
