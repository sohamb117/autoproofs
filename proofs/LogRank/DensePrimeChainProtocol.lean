import proofs.LogRank.DenseChainProtocol
import proofs.LogRank.DensePrimeHistory
import proofs.LogRank.DensePrimeProtocol
import proofs.LogRank.DensePrimeTerminal

/-! Charging each successful slab to the rank of its own prime before the
hit bounds the total number of phases, even if different real-rank levels
interleave in one prime-rank range. -/

namespace LogRank.DensePrimeChainProtocol

open Matrix RankCutProtocol RankWidthDrop UniversalCompletion DensePrimeProtocol

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def Step (M : Matrix X Y ℤ) (g : ℕ) (U V : DenseChainProtocol.State X Y) : Prop :=
  V.1 ⊆ U.1 ∧ V.2 ⊆ U.2 ∧ ∃ p : Nat.Primes, 0<primeRank p M U.1 U.2 ∧
    g*primeRank p M V.1 V.2 ≤ (g-1)*primeRank p M U.1 U.2

def PackLimit (M : Matrix X Y ℤ) (g B : ℕ) : Prop :=
  ∀ P Q, 0<rk ℝ M P Q → ∀ E : Finset Nat.Primes,
    (∀ p∈E,rk ℝ M P Q ≤ 2*g*(rk ℝ M P Q-primeRank p M P Q)) → E.card ≤ B

omit [DecidableEq X] [DecidableEq Y] in
/-- Universal length bound for a chain of nested hit rectangles. -/
theorem bounded_of_packing (M : Matrix X Y ℤ) (g d B : ℕ)
    (hg : 0<g) (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 2^d)
    (pack : PackLimit M g B) (a : ℕ → DenseChainProtocol.State X Y) (n : ℕ) (path : ∀ j<n,Step M g (a j) (a (j+1))) :
    n ≤ (2*g*(d+1))*(B+1) := by
  classical
  let t (j : ℕ) := a (min j n)
  let m (j : ℕ) (p : Nat.Primes) := primeRank p M (t j).1 (t j).2
  let s (j : ℕ) := rk ℝ M (t j).1 (t j).2
  have here (j : Fin n) : t j = a j := by simp [t,j.isLt.le]
  have after (j : Fin n) : t (j.val+1)=a (j.val+1) := by simp [t,show j.val+1≤n by omega]
  have active (j : Fin n) : ∃ p : Nat.Primes, 0<m j p ∧ g*m (j.val+1) p ≤ (g-1)*m j p := by
    simpa only [m,here,after] using (path j j.isLt).2.2
  choose idx positive drop using active
  have adjacent (j : ℕ) (p : Nat.Primes) : m (j+1) p ≤ m j p := by
    by_cases before : j<n
    · have edge := path j before
      simpa only [m,t,min_eq_left before.le,min_eq_left (show j+1≤n by omega)] using
        (rank_mono (M.map (Int.castRingHom (ZMod p.val))) edge.1 edge.2.1)
    · simp [m,t,min_eq_right (show n≤j by omega),min_eq_right (show n≤j+1 by omega)]
  have mono {a b : ℕ} (ab : a≤b) (p : Nat.Primes) : m b p ≤ m a p :=
    (show Antitone (fun j ↦ m j p) from antitone_nat_of_succ_le (fun j ↦ adjacent j p)) ab
  have top (j : ℕ) : s j ≤ 2^d :=
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val).trans rank
  exact DensePrimeHistory.length_le n d g B hg m s idx (fun j ↦ top j)
    (fun j p ↦ under_real M p _ _) (fun h p ↦ mono h p) positive drop
    (fun j pos E lose ↦ pack (t j).1 (t j).2 pos E lose)

omit [DecidableEq X] [DecidableEq Y] in
theorem packing (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (g d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 2^d) : PackLimit M g (2*g*d) := by
  intro P Q pos E lose
  have top : rk ℝ M P Q ≤ 2^d :=
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val).trans rank
  exact DensePrimeTerminal.packing M binary g d P Q pos top E lose

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem progress (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w : ℕ) (hq : 0<q) (corner : Corners M f q w) :
    DenseChainProtocol.Progress M (Step M (2*q)) f (w+1) := by
  intro P Q U hu V hv
  by_cases small : ∃ p : Nat.Primes, primeRank p M U V ≤ w
  · obtain ⟨p,low⟩ := small
    exact Or.inl (cheap (ZMod p.val) M binary U V _ (Nat.add_le_add_right low 1))
  have positive (p : Nat.Primes) : 0<primeRank p M U V :=
    (Nat.lt_of_not_ge (fun h ↦ small ⟨p,h⟩) : w<primeRank p M U V).trans_le' (Nat.zero_le _)
  have lift {L : Finset X} {S : Finset Y} (l : L⊆U) (r : S⊆V) (p : Nat.Primes)
      (hit : (2*q)*primeRank p M L S ≤ (2*q-1)*primeRank p M U V) : Step M (2*q) (P,Q) (L,S) := by
    have mono : primeRank p M U V ≤ primeRank p M P Q := rank_mono _ hu hv
    exact ⟨l.trans hu,r.trans hv,p,(positive p).trans_le mono,hit.trans (Nat.mul_le_mul_left _ mono)⟩
  rcases to_slabs M binary f q w hq corner U V with done|⟨L,l,den,p,hit⟩|⟨S,r,den,p,hit⟩
  · exact Or.inl done
  · exact Or.inr (Or.inl ⟨L,l,den,lift l Finset.Subset.rfl p hit⟩)
  · exact Or.inr (Or.inr ⟨S,r,den,lift Finset.Subset.rfl r p hit⟩)

/-- For any unrestricted-prime hereditary corner test, the number of
interactive phases is at most (2g(d+1))(2gd+1) with g=2q. -/
theorem protocol_of_packing (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a q w d B : ℕ) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (pack : PackLimit M (2*q) B) (corner : Corners M (2^a) q w) :
    let g := 2*q
    ∃ p : Protocol X Y, p.cost ≤ (2*(a+d+1))*((2*g*(d+1))*(B+1))+w+1 ∧
      ∀ x y,p.eval x y=M x y := by
  classical
  let r := (M.map (Int.castRingHom ℝ)).rank
  let g := 2*q
  have hg : 0<g := by dsimp [g]; omega
  obtain ⟨P,Q,row,col,size,correct⟩ := DenseRankRepresentatives.choose ℝ M binary
  have messages : 2^a*(2*r+1)+1 ≤ 2^(a+d+1) := by
    have step := Nat.mul_le_mul_left ((2:ℕ)^a) (Nat.mul_le_mul_left 2 rank)
    have eqn : 2^(a+d+1) = (2:ℕ)^a*(2*2^d) := by rw [pow_succ,pow_add]; ring
    rw [eqn]
    change 2^a*(2*(r+1)) ≤ _ at step
    have sum : (2:ℕ)^a*(2*(r+1))=2^a*(2*r+1)+2^a := by ring
    have : 0 < (2:ℕ)^a := by positivity
    omega
  obtain ⟨p,hp,ev⟩ := DenseChainProtocol.protocol M (Step M g) (w+1) (2^a) (2*r) (a+d+1)
    ((2*g*(d+1))*(B+1)) (by positivity) messages
    (bounded_of_packing M g d B hg ((Nat.le_succ _).trans rank) pack) (progress M binary _ q w hq corner) P Q size
  exact ⟨p.restrict row col,by simpa only [Protocol.cost_restrict,Nat.add_assoc] using hp,
    fun x y ↦ (Protocol.eval_restrict ..).trans ((ev (row x) (col y)).trans (correct x y))⟩

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a q w d : ℕ) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corner : Corners M (2^a) q w) :
    let g := 2*q
    ∃ p : Protocol X Y, p.cost ≤ (2*(a+d+1))*((2*g*(d+1))*(2*g*d+1))+w+1 ∧
      ∀ x y,p.eval x y=M x y := by
  exact protocol_of_packing M binary a q w d (2*(2*q)*d) hq rank
    (packing M binary (2*q) d ((Nat.le_succ _).trans rank)) corner

/-- Large primes cost more factors of the same nonzero integer minor. The
parameter u can be chosen to reduce the exceptional-prime count. -/
theorem weighted_protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a q w d u : ℕ) (hq : 0<q) (hu : 0<u) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corner : Corners M (2^a) q w) :
    let g := 2*q
    let B := 2^u+2*g*d/u
    ∃ p : Protocol X Y, p.cost ≤ (2*(a+d+1))*((2*g*(d+1))*(B+1))+w+1 ∧
      ∀ x y,p.eval x y=M x y := by
  apply protocol_of_packing M binary a q w d _ hq rank _ corner
  intro P Q pos E low
  have cap : rk ℝ M P Q ≤ 2^d := (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ))
    Subtype.val Subtype.val).trans ((Nat.le_succ _).trans rank)
  exact DensePrimePopulation.section_card M binary P Q (2*q) d u hu pos cap E low

end LogRank.DensePrimeChainProtocol
