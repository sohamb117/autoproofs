import proofs.LogRank.DenseRankWindows
import proofs.LogRank.DenseFieldCorners
import proofs.LogRank.DensePrimePacking

/-! At each residual rectangle, any prime may certify a dense fractional
rank drop. The bit bound depends only on real rank and the density, loss
and stopping parameters. -/

namespace LogRank.DensePrimeProtocol

open Matrix RankCutProtocol RankWidthDrop UniversalCompletion

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
noncomputable abbrev primeRank (p : Nat.Primes) (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) :=
  rk (ZMod p.val) M P Q

/-- The choice of prime here is unrestricted and can depend on the entire
current rectangle. No finite list is given or charged. -/
def Corners (M : Matrix X Y ℤ) (f q w : ℕ) : Prop :=
  ∀ P Q, (∀ p : Nat.Primes, w < primeRank p M P Q) →
    ∃ L ⊆ P, ∃ S ⊆ Q, P.card*Q.card ≤ f*(L.card*S.card) ∧
      ∃ p : Nat.Primes, q*primeRank p M L S ≤ (q-1)*primeRank p M P Q

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem under_real (M : Matrix X Y ℤ) (p : Nat.Primes) (P : Finset X) (Q : Finset Y) :
    primeRank p M P Q ≤ rk ℝ M P Q :=
  IntegerRankReduction.cast_rank_le (sectionMatrix M P Q) (ZMod p.val) ℝ

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem to_slabs (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w : ℕ) (hq : 0<q) (corner : Corners M f q w) :
    DenseRankWindows.Slabs (fun p ↦ primeRank p M) M f (2*q) (w+1) := by
  classical
  intro P Q
  by_cases small : ∃ p : Nat.Primes, primeRank p M P Q ≤ w
  · obtain ⟨p,low⟩ := small
    exact Or.inl (cheap (ZMod p.val) M binary P Q _ (Nat.add_le_add_right low 1))
  have hard (p : Nat.Primes) : w < primeRank p M P Q := Nat.lt_of_not_ge (fun h ↦ small ⟨p,h⟩)
  obtain ⟨L,subL,S,subS,dense,p,low⟩ := corner P Q hard
  let R := M.map (Int.castRingHom (ZMod p.val))
  have nonzero := hard p
  have bound1 : primeRank p M P Q ≤ P.card := (sectionMatrix R P Q).rank_le_card_height.trans_eq (Fintype.card_coe P)
  have bound2 : primeRank p M P Q ≤ Q.card := (sectionMatrix R P Q).rank_le_card_width.trans_eq (Fintype.card_coe Q)
  obtain ⟨rowDense,colDense⟩ := DenseFieldCorners.marginals _ _ _ _ _ (by omega) (by omega) (Finset.card_le_card subL) (Finset.card_le_card subS) dense
  have slabs := OneSidedCutRank.diagonals R P Q subL (Finset.Subset.refl P) (Finset.Subset.refl Q) subS
  have bound : primeRank p M L Q + primeRank p M P S ≤ primeRank p M P Q + primeRank p M L S :=
    slabs.trans (Nat.add_le_add_left (Nat.min_le_left ..) _)
  rcases DenseFieldCorners.slab_drop _ _ _ _ _ hq bound low with row|col
  · exact Or.inr (Or.inl ⟨L,subL,rowDense,p,row⟩)
  · exact Or.inr (Or.inr ⟨S,subS,colDense,p,col⟩)

private theorem deficit (g R s t : ℕ) (hg : 0<g) (band : (2*g-1)*R < 2*g*s)
    (low : g*t ≤ (g-1)*R) (sr : s ≤ R) (ts : t ≤ s) : s ≤ 2*g*(s-t) := by
  have a := Nat.add_mul (g-1) 1 R
  have b := Nat.add_mul (2*g-1) 1 R
  rw [Nat.sub_add_cancel hg,one_mul] at a
  rw [Nat.sub_add_cancel (by omega),one_mul] at b
  have split : 2*g*(s-t)+2*g*t=2*g*s := by rw [← Nat.mul_add,Nat.sub_add_cancel ts]
  simp only [Nat.mul_assoc] at b band split ⊢
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem packed (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (g d : ℕ) (hg : 0<g) : DenseRankWindows.Packed (rk ℝ M) (fun p ↦ primeRank p M) g d (2*g*d) := by
  classical
  intro R cap P Q below band E chosen
  let A := sectionMatrix M P Q
  let s := rk ℝ M P Q
  have ss : s ≤ R := below
  have pos : 0<s := by
    by_contra! h
    have z : rk ℝ M P Q = 0 := Nat.eq_zero_of_le_zero h
    simp [z] at band
  let vals := E.map (Function.Embedding.subtype (fun p : ℕ ↦ p.Prime))
  have isprime (p : ℕ) (hp : p∈vals) : p.Prime := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hp
    exact u.property
  have losses (p : ℕ) (hp : p∈vals) : s ≤ 2*g*(s-(A.map (Int.castRingHom (ZMod p))).rank) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
    exact deficit g R s (primeRank u M P Q) hg band (chosen u hu) ss (under_real M u P Q)
  have count := DensePrimePacking.matrix_card A (fun x y ↦ binary x.val y.val) s rfl pos g d (ss.trans cap) vals isprime losses
  simpa only [vals,Finset.card_map] using count

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- On one designated corner that retains nearly all the parent's real
rank, the total binary length of every prime certifying a fractional drop
is bounded. This gives a finite search bound on such witnesses. -/
theorem certificate_weight (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P L : Finset X) (Q S : Finset Y) (hL : L⊆P) (hS : S⊆Q) (q d : ℕ) (hq : 0<q)
    (dim : rk ℝ M P Q ≤ 2^d)
    (retained : (2*q-1)*rk ℝ M P Q < (2*q)*rk ℝ M L S)
    (E : Finset ℕ) (prime : ∀ p∈E,p.Prime)
    (drop : ∀ p, ∀ hp : p∈E, q*primeRank ⟨p,prime p hp⟩ M L S ≤
        (q-1)*primeRank ⟨p,prime p hp⟩ M P Q) :
    (∑ p ∈ E,p.log2) ≤ 2*q*d := by
  let A := sectionMatrix M L S
  let s := rk ℝ M L S
  have sr : s ≤ rk ℝ M P Q := rank_mono _ hL hS
  have pos : 0 < s := by
    by_contra! h
    have z : rk ℝ M L S=0 := Nat.eq_zero_of_le_zero h
    simp [z] at retained
  apply DensePrimePacking.matrix_charge A (fun x y ↦ binary x.val y.val) s rfl pos q d (sr.trans dim) E prime
  · intro p hp
    let u : Nat.Primes := ⟨p,prime p hp⟩
    have low := (drop p hp).trans (Nat.mul_le_mul_left (q-1) (under_real M u P Q))
    exact deficit q _ s (primeRank u M L S) hq retained low sr (under_real M u L S)
  · intro p hp
    exact (Nat.le_log2 (Nat.Prime.ne_zero (prime p hp))).mp (Nat.le_refl _)

/-- An explicit worst-case public deterministic bound for arbitrary binary
matrices satisfying the adaptive prime corner hypothesis. With fixed q it
is O((a+d) q³ d³ + w) for d≥1. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a q w d : ℕ) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank+1 ≤ 2^d)
    (corner : Corners M (2^a) q w) :
    let g := 2*q
    let h := a+d+1
    let B := 2*g*d
    ∃ p : Protocol X Y, p.cost ≤ ((2*h)*(g*(B*d+1)))*((2*g)*(d+1))+(w+1) ∧
      ∀ x y,p.eval x y=M x y := by
  classical
  let r := (M.map (Int.castRingHom ℝ)).rank
  let g := 2*q
  have hg : 0<g := by dsimp [g]; omega
  obtain ⟨P,Q,row,col,size,correct⟩ := DenseRankRepresentatives.choose ℝ M binary
  have rank0 : rk ℝ M P Q ≤ 2^d :=
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val).trans ((Nat.le_succ _).trans rank)
  have messages : 2^a*(2*r+1)+1 ≤ 2^(a+d+1) := by
    have step := Nat.mul_le_mul_left ((2:ℕ)^a) (Nat.mul_le_mul_left 2 rank)
    have eqn : 2^(a+d+1) = (2:ℕ)^a * (2*2^d) := by rw [pow_succ,pow_add]; ring
    rw [eqn]
    change 2^a*(2*(r+1)) ≤ _ at step
    have sum : (2:ℕ)^a*(2*(r+1))=2^a*(2*r+1)+2^a := by ring
    have : 0 < (2:ℕ)^a := by positivity
    omega
  obtain ⟨p,hp,ev⟩ := DenseRankWindows.protocol (rk ℝ M) (fun p ↦ primeRank p M) M (2^a) g (w+1)
    (2*r) (a+d+1) d (2*g*d) (by positivity) hg messages
    (fun a b ↦ rank_mono _ a b) (fun i {_ _ _ _} a b ↦ rank_mono _ a b) (under_real M)
    (fun i U V z ↦ cheap (ZMod i.val) M binary U V _ (Nat.add_le_add_right (z.le.trans (Nat.zero_le _)) 1))
    (fun U V z ↦ cheap ℝ M binary U V _ (by omega))
    (to_slabs M binary _ q w hq corner) (packed M binary g d hg) P Q size rank0
  exact ⟨p.restrict row col,by simpa only [Protocol.cost_restrict] using hp,
    fun x y ↦ (Protocol.eval_restrict ..).trans ((ev (row x) (col y)).trans (correct x y))⟩

end LogRank.DensePrimeProtocol
