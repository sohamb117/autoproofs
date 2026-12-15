import proofs.LogRank.DenseCharacteristicTransfer
import proofs.LogRank.RowBranchProtocol

/-! Prime-field rank losses on dense subsets of the rows bound the number
of full row profiles. All columns remain present throughout the descent. -/

namespace LogRank.DensePrimeRowProfiles

open Matrix RankCutProtocol RankWidthDrop DenseRankWindows DensePrimeProtocol XorCoverProtocol UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Each high-rank set of rows contains a dense subset that loses rank in
some prime characteristic. It retains all original columns. -/
def Corners (M : Matrix X Y ℤ) (f q w : ℕ) : Prop :=
  ∀ P, (∀ p : Nat.Primes,w < primeRank p M P Finset.univ) →
    ∃ L⊆P, P.card ≤ f*L.card ∧ ∃ p : Nat.Primes,
      q*primeRank p M L Finset.univ ≤ (q-1)*primeRank p M P Finset.univ

omit [Fintype X] in
/-- The rank witness may come from any collection of fields. -/
theorem corners_of_field {I : Type*} (F : I → Type*) [∀ i,Field (F i)]
    (M : Matrix X Y ℤ) (f q w : ℕ) (hits :
      ∀ P, (∀ i,w < rk (F i) M P Finset.univ) → ∃ L⊆P, P.card ≤ f*L.card ∧
        ∃ i,q*rk (F i) M L Finset.univ ≤ (q-1)*rk (F i) M P Finset.univ) : Corners M f q w := by
  intro P hard
  let A := sectionMatrix M P Finset.univ
  have large (i : I) : w < rk (F i) M P Finset.univ := by
    obtain ⟨p,same,_⟩ := DenseCharacteristicTransfer.witness A A (F i)
    exact (hard p).trans_eq same
  obtain ⟨L,sub,dense,i,drop⟩ := hits P large
  obtain ⟨p,same,low⟩ := DenseCharacteristicTransfer.witness A (sectionMatrix M L Finset.univ) (F i)
  change primeRank p M P Finset.univ = rk (F i) M P Finset.univ at same
  change primeRank p M L Finset.univ ≤ rk (F i) M L Finset.univ at low
  exact ⟨L,sub,dense,p,(Nat.mul_le_mul_left q low).trans (drop.trans_eq (congrArg (fun r ↦ (q-1)*r) same.symm))⟩

omit [Fintype X] in
private theorem window (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w d : ℕ) (hf : 0<f) (hq : 0<q) (corners : Corners M f q w)
    (P : Finset X) (root : rk ℝ M P Finset.univ ≤ 2^d) :
    ∃ L⊆P, P.card ≤ f^(q*((2*q*d)*d+1))*L.card ∧
      ((2*q)*rk ℝ M L Finset.univ ≤ (2*q-1)*rk ℝ M P Finset.univ ∨
        ∃ p : Nat.Primes,primeRank p M L Finset.univ ≤ w) := by
  classical
  let H (U : Finset X) (_ : Finset Unit) := rk ℝ M U Finset.univ
  let m (p : Nat.Primes) (U : Finset X) (_ : Finset Unit) := primeRank p M U Finset.univ
  let done (U : Finset X) (_ : Finset Unit) := ∃ p : Nat.Primes,primeRank p M U Finset.univ ≤ w
  have advance (U : Finset X) (V : Finset Unit) : done U V ∨ ∃ L⊆U,∃ S⊆V,
      U.card*V.card ≤ f*(L.card*S.card) ∧ ∃ p, q*m p L S ≤ (q-1)*m p U V := by
    by_cases low : done U V
    · exact Or.inl low
    · obtain ⟨L,hL,dense,p,hit⟩ := corners U (fun p ↦ Nat.lt_of_not_ge (fun e ↦ low ⟨p,e⟩))
      exact Or.inr ⟨L,hL,V,Finset.Subset.rfl,by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right V.card dense,p,hit⟩
  have pack : Packed H m q d (2*q*d) := by
    intro R lim U V
    exact DensePrimeProtocol.packed M binary q d hq R lim U Finset.univ
  obtain ⟨L,sub,S,_,density,answer⟩ := DensePrimeDescent.nested H m done f q (2*q*d) d hf hq
    (fun {_ _ _ _} h _ ↦ rank_mono _ h Finset.Subset.rfl)
    (fun p {_ _ _ _} h _ ↦ rank_mono _ h Finset.Subset.rfl)
    (fun p U _ ↦ under_real M p U Finset.univ)
    (fun p _ _ equal ↦ ⟨p,equal.trans_le (Nat.zero_le w)⟩)
    advance pack P Finset.univ root
  have small : S.card ≤ 1 := S.card_le_univ.trans_eq Fintype.card_unit
  have tight := Nat.mul_le_mul_left (f^(q*((2*q*d)*d+1))) (Nat.mul_le_mul_left L.card small)
  exact ⟨L,sub,by simpa only [Finset.card_univ,Fintype.card_unit,Nat.mul_one] using density.trans tight,answer⟩

/-- Distinct full binary row signatures are bounded without interaction and
without charging for the number of available prime characteristics. -/
theorem profiles_exact (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (f q w d : ℕ) (hf : 0<f)
    (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corners : Corners M f q w) :
    (rows M).card ≤ f^((q*((2*q*d)*d+1))*((2*q)*(d+1)))*2^w := by
  classical
  obtain ⟨P,send,inject,same⟩ := DenseRankRepresentatives.representatives (rowBits M)
  have rootSize : (rows M).card ≤ P.card := by
    have cover : rows M ⊆ P.image (rowBits M) := by
      intro z hz
      obtain ⟨x,hx⟩ := (mem_rows M z).mp hz
      exact Finset.mem_image.mpr ⟨(send x).val,(send x).property,(same x).trans hx⟩
    exact (Finset.card_le_card cover).trans Finset.card_image_le
  have small (U : Finset X) (sub : U⊆P) (p : Nat.Primes) (low : primeRank p M U Finset.univ ≤ w) :
      U.card ≤ 2^w := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    have count := RowBranchProtocol.count_rank (ZMod p.val) M binary U
    have injOn : Set.InjOn (rowBits M) (U : Set X) := by
      intro x hx y hy equal
      have eqn := inject (a₁:= (⟨x,sub hx⟩ : P)) (a₂:= (⟨y,sub hy⟩ : P)) equal
      exact congrArg Subtype.val eqn
    rw [Finset.card_image_of_injOn injOn] at count
    exact count.trans (Nat.pow_le_pow_right (by decide) low)
  let k := q*((2*q*d)*d+1)
  let F := f^k
  let n := (2*q)*(d+1)
  have positive : 0<F := pow_pos hf _
  have bound (U : Finset X) : rk ℝ M U Finset.univ ≤ 2^d :=
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val).trans
      ((Nat.le_succ _).trans rank)
  have rec (t j : ℕ) (time : j+t=n) (U : Finset X) (sub : U⊆P)
      (budget : rk ℝ M U Finset.univ ≤ cap (2*q) d j) : U.card ≤ F^t*2^w := by
    induction t generalizing j U with
    | zero =>
      simp only [Nat.add_zero] at time
      rw [time,cap_zero (2*q) d (by omega)] at budget
      let p : Nat.Primes := ⟨2,Nat.prime_two⟩
      have hit := (under_real M p U Finset.univ).trans budget
      simpa only [pow_zero,one_mul] using small U sub p (hit.trans (Nat.zero_le _))
    | succ t ih =>
      obtain ⟨L,hL,dense,drop|⟨p,lo⟩⟩ := window M binary f q w d hf hq corners U (bound U)
      · have next := less_cap (2*q) d j _ _ (by omega) budget drop
        have count := ih (j+1) (by omega) L (hL.trans sub) next
        simpa only [F,k,pow_succ',Nat.mul_assoc] using dense.trans (Nat.mul_le_mul_left F count)
      · have estimate := (small L (hL.trans sub) p lo).trans
          (Nat.le_mul_of_pos_left _ (pow_pos positive t))
        simpa only [F,k,pow_succ',Nat.mul_assoc] using dense.trans (Nat.mul_le_mul_left F estimate)
  have count := rec n 0 (by simp) P Finset.Subset.rfl (bound P)
  simpa only [F,n,k,←pow_mul] using rootSize.trans count

/-- The bit exponent when each relative row density is at least 2^(-a). -/
theorem profiles (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (a q w d : ℕ)
    (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corners : Corners M (2^a) q w) :
    (rows M).card ≤ 2^(a*((q*((2*q*d)*d+1))*((2*q)*(d+1)))+w) := by
  simpa only [←pow_mul,←pow_add] using profiles_exact M binary (2^a) q w d (by positivity) hq rank corners

/-- Alice transmits her full row profile, and Bob announces its entry. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (a q w d : ℕ)
    (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corners : Corners M (2^a) q w) :
    ∃ p : Protocol X Y,p.cost ≤ a*((q*((2*q*d)*d+1))*((2*q)*(d+1)))+w+1 ∧ ∀ x y,p.eval x y=M x y :=
  TwoMessageProtocol.few_rows M binary _ (profiles M binary a q w d hq rank corners)

end LogRank.DensePrimeRowProfiles
