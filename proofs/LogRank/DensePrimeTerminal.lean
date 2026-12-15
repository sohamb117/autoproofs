import proofs.LogRank.DensePrimeRowProfiles
import proofs.LogRank.DensePrimeHistory
import proofs.LogRank.DensePrimePopulation

/-! A uniform bound on the number of successive field-rank hits yields a
single dense terminal subset. The same extraction applies to rectangles
and to row subsets retaining all columns. -/

namespace LogRank.DensePrimeTerminal

open Matrix RankCutProtocol RankWidthDrop DensePrimeProtocol UniversalCompletion XorCoverProtocol

/-- Following a dense nested successor whenever the state is nonterminal
must produce a terminal state before the forbidden path length. -/
theorem terminal_of_no_path {Z : Type*} [Preorder Z] (size : Z → ℕ) (done : Z → Prop)
    (good : Z → Z → Prop) (f t : ℕ) (hf : 0<f) (start : Z)
    (advance : ∀ z, ¬done z → ∃ y≤z, size z ≤ f*size y ∧ good z y)
    (no_path : ∀ walk : ℕ → Z, walk 0=start → Antitone walk →
      (∀ j : Fin (t+1),good (walk j.val) (walk (j.val+1))) → False) :
    ∃ z≤start, size start ≤ f^t*size z ∧ done z := by
  classical
  have available (z : Z) : ∃ y≤z, size z ≤ f*size y ∧ (¬done z → good z y) := by
    by_cases terminal : done z
    · exact ⟨z,le_rfl,Nat.le_mul_of_pos_left _ hf,fun h ↦ (h terminal).elim⟩
    · obtain ⟨y,sub,density,ok⟩ := advance z terminal
      exact ⟨y,sub,density,fun _ ↦ ok⟩
  choose next bounds using available
  let walk (j : ℕ) := next^[j] start
  have base : walk 0=start := rfl
  have step (j : ℕ) : walk (j+1)=next (walk j) := Function.iterate_succ_apply' ..
  have decreasing : Antitone walk := antitone_nat_of_succ_le (fun j ↦ by
    rw [step]; exact (bounds _).1)
  have volume (j : ℕ) : size start ≤ f^j*size (walk j) := by
    induction j with
    | zero => simp [base]
    | succ j ih =>
      rw [step,pow_succ,Nat.mul_assoc]
      exact ih.trans (Nat.mul_le_mul_left _ (bounds _).2.1)
  have stop : ∃ j≤t,done (walk j) := by
    by_contra! missing
    apply no_path walk base decreasing
    intro j
    rw [step]
    exact (bounds _).2.2 (missing j.val (Nat.le_of_lt_succ j.isLt))
  obtain ⟨j,le,finished⟩ := stop
  exact ⟨walk j,(decreasing (Nat.zero_le j)).trans_eq base,
    (volume j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hf le)),finished⟩

/-- Uniformly bounded packing forces a dense terminal state. Ranks and the
field may depend on the entire path. Terminal states can be any predicate. -/
theorem terminal {Z I : Type*} [Preorder Z] [DecidableEq I] (size H : Z → ℕ)
    (m : I → Z → ℕ) (done : Z → Prop) (f q d B : ℕ) (hf : 0<f) (hq : 0<q) (start : Z)
    (top : H start ≤ 2^d) (hm : Monotone H) (mm : ∀ p,Monotone (m p))
    (under : ∀ p z,m p z ≤ H z)
    (pack : ∀ z≤start,0<H z → ∀ E : Finset I,(∀ p∈E,H z ≤ 2*q*(H z-m p z)) → E.card ≤ B)
    (advance : ∀ z,¬done z → ∃ y≤z,size z ≤ f*size y ∧
      ∃ p,0<m p z ∧ q*m p y ≤ (q-1)*m p z) :
    ∃ z≤start,size start ≤ f^((2*q*(d+1))*(B+1))*size z ∧ done z := by
  classical
  let L := (2*q*(d+1))*(B+1)
  apply terminal_of_no_path size done
    (fun z y ↦ ∃ p,0<m p z ∧ q*m p y ≤ (q-1)*m p z) f L hf start advance
  intro walk initial dec hits
  let pick (j : Fin (L+1)) := (hits j).choose
  have below (j : ℕ) : walk j ≤ start := (dec (Nat.zero_le j)).trans_eq initial
  have cap := DensePrimeHistory.length_le (L+1) d q B hq (fun j p ↦ m p (walk j))
    (fun j ↦ H (walk j)) pick (fun j ↦ (hm (below j.val)).trans top)
    (fun j p ↦ under p (walk j.val)) (fun {_ _} h p ↦ mm p (dec h))
    (fun j ↦ (hits j).choose_spec.1) (fun j ↦ (hits j).choose_spec.2)
    (fun j ↦ pack (walk j.val) (below j.val))
  exact Nat.not_succ_le_self L cap

variable {X Y : Type*}

/-- At a binary rectangle of positive real rank s, only 2qd primes can
each lose at least s/(2q) of the rank. -/
theorem packing (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (q d : ℕ) (P : Finset X) (Q : Finset Y) (pos : 0<rk ℝ M P Q)
    (bound : rk ℝ M P Q ≤ 2^d) (E : Finset Nat.Primes)
    (loss : ∀ p∈E,rk ℝ M P Q ≤ 2*q*(rk ℝ M P Q-primeRank p M P Q)) :
    E.card ≤ 2*q*d := by
  classical
  let A := sectionMatrix M P Q
  let vals := E.map (Function.Embedding.subtype (fun p : ℕ ↦ p.Prime))
  have isprime (p : ℕ) (hp : p∈vals) : p.Prime := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hp
    exact u.property
  have loses (p : ℕ) (hp : p∈vals) :
      rk ℝ M P Q ≤ 2*q*(rk ℝ M P Q-(A.map (Int.castRingHom (ZMod p))).rank) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hp
    exact loss u hu
  have count := DensePrimePacking.matrix_card A (fun x y ↦ binary x.val y.val) (rk ℝ M P Q) rfl pos q d bound vals isprime loses
  simpa only [vals,Finset.card_map] using count

/-- Every positive-rank binary section has at most B simultaneously
deficient prime characteristics at the working scale. -/
def Packing (M : Matrix X Y ℤ) (q d B : ℕ) : Prop :=
  ∀ (P : Finset X) (Q : Finset Y),0<rk ℝ M P Q → rk ℝ M P Q ≤ 2^d →
    ∀ E : Finset Nat.Primes,
    (∀ p∈E,rk ℝ M P Q ≤ 2*q*(rk ℝ M P Q-primeRank p M P Q)) → E.card ≤ B

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- A nested rectangle of low rank in a single prime field. -/
theorem prime_terminal_of_packing (M : Matrix X Y ℤ) (f q w d B : ℕ) (hf : 0<f) (hq : 0<q)
    (pack : Packing M q d B) (corners : DensePrimeProtocol.Corners M f q w)
    (P : Finset X) (Q : Finset Y) (limit : rk ℝ M P Q ≤ 2^d) :
    ∃ L⊆P,∃ S⊆Q,P.card*Q.card ≤ f^((2*q*(d+1))*(B+1))*(L.card*S.card) ∧
      ∃ p : Nat.Primes,primeRank p M L S ≤ w := by
  classical
  let H (z : Finset X × Finset Y) := rk ℝ M z.1 z.2
  let m (p : Nat.Primes) (z : Finset X × Finset Y) := primeRank p M z.1 z.2
  let done (z : Finset X × Finset Y) := ∃ p : Nat.Primes,m p z ≤ w
  have hm : Monotone H := fun _ _ h ↦ rank_mono _ h.1 h.2
  have mm : ∀ p,Monotone (m p) := fun _ _ _ h ↦ rank_mono _ h.1 h.2
  have advance (z : Finset X × Finset Y) (ongoing : ¬done z) := corners z.1 z.2
    (fun p ↦ Nat.lt_of_not_ge (fun le ↦ ongoing ⟨p,le⟩))
  obtain ⟨z,sub,density,low⟩ := terminal (fun z : Finset X × Finset Y ↦ z.1.card*z.2.card)
    H m done f q d B hf hq (P,Q) limit hm mm (fun p z ↦ under_real M p z.1 z.2)
    (fun z sub pos ↦ pack z.1 z.2 pos ((hm sub).trans limit)) (by
      intro u ongoing
      obtain ⟨L,hl,S,hs,den,p,hit⟩ := advance u ongoing
      exact ⟨(L,S),⟨hl,hs⟩,den,p,
        Nat.zero_lt_of_lt (Nat.lt_of_not_ge (fun le ↦ ongoing ⟨p,le⟩)),hit⟩)
  exact ⟨z.1,sub.1,z.2,sub.2,density,low⟩

/-- Determinant packing gives a quadratic bound on the density exponent. -/
theorem prime_terminal (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w d : ℕ) (hf : 0<f) (hq : 0<q) (corners : DensePrimeProtocol.Corners M f q w)
    (P : Finset X) (Q : Finset Y) (limit : rk ℝ M P Q ≤ 2^d) :
    ∃ L⊆P,∃ S⊆Q,P.card*Q.card ≤ f^((2*q*(d+1))*(2*q*d+1))*(L.card*S.card) ∧
      ∃ p : Nat.Primes,primeRank p M L S ≤ w :=
  prime_terminal_of_packing M f q w d (2*q*d) hf hq (packing M binary q d) corners P Q limit

/-- Splitting small and large primes can improve the packing cost. -/
theorem prime_terminal_weighted (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w d u : ℕ) (hf : 0<f) (hq : 0<q) (hu : 0<u) (corners : DensePrimeProtocol.Corners M f q w)
    (P : Finset X) (Q : Finset Y) (limit : rk ℝ M P Q ≤ 2^d) :
    ∃ L⊆P,∃ S⊆Q,P.card*Q.card ≤ f^((2*q*(d+1))*(2^u+(2*q*d)/u+1))*(L.card*S.card) ∧
      ∃ p : Nat.Primes,primeRank p M L S ≤ w :=
  prime_terminal_of_packing M f q w d _ hf hq
    (fun U V ↦ DensePrimePopulation.section_card M binary U V q d u hu) corners P Q limit

/-- A public protocol on a restricted rectangle yields a constant
subrectangle. Mapping subtype labels back to their original labels also
handles rectangles with an empty side. -/
theorem monochrome_of_works (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (b : ℕ)
    (work : Works M P Q b) :
    ∃ L⊆P,∃ S⊆Q,∃ c : ℤ,(∀ x∈L,∀ y∈S,M x y=c) ∧
      P.card*Q.card ≤ 2^b*(L.card*S.card) := by
  classical
  obtain ⟨p,cost,ev⟩ := work
  obtain ⟨L,_,S,_,c,mono,large⟩ := p.rectangle Finset.univ Finset.univ
  let row := Function.Embedding.subtype (fun x ↦ x∈P)
  let col := Function.Embedding.subtype (fun y ↦ y∈Q)
  refine ⟨L.map row,?_,S.map col,?_,c,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  · intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hy
    exact a.property
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact (ev a v).symm.trans (mono a ha v hv)
  · simpa only [Finset.card_map,Finset.card_univ,Fintype.card_coe] using
      large.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) cost))

/-- Following weighted prime-rank hits to a low-rank rectangle and
choosing a largest leaf of its protocol gives a monochromatic rectangle. -/
theorem monochrome_weighted (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w d u : ℕ) (hf : 0<f) (hq : 0<q) (hu : 0<u) (corners : DensePrimeProtocol.Corners M f q w)
    (P : Finset X) (Q : Finset Y) (limit : rk ℝ M P Q ≤ 2^d) :
    ∃ L⊆P,∃ S⊆Q,∃ c : ℤ,(∀ x∈L,∀ y∈S,M x y=c) ∧
      P.card*Q.card ≤ (f^((2*q*(d+1))*(2^u+(2*q*d)/u+1))*2^(w+1))*(L.card*S.card) := by
  obtain ⟨U,hU,V,hV,area,p,small⟩ :=
    prime_terminal_weighted M binary f q w d u hf hq hu corners P Q limit
  obtain ⟨L,hL,S,hS,c,mono,dense⟩ := monochrome_of_works M U V (w+1)
    (cheap (ZMod p.val) M binary U V _ (Nat.succ_le_succ small))
  exact ⟨L,hL.trans hU,S,hS.trans hV,c,mono,by
    simpa only [Nat.mul_assoc] using area.trans (Nat.mul_le_mul_left _ dense)⟩

variable [Fintype Y]

/-- Retaining every column bounds the number of distinct profiles once
the initial subset contains a single representative of each profile. -/
theorem row_terminal (M : Matrix X Y ℤ) (f q w d B : ℕ) (hf : 0<f) (hq : 0<q)
    (pack : Packing M q d B) (corners : DensePrimeRowProfiles.Corners M f q w)
    (P : Finset X) (limit : rk ℝ M P Finset.univ ≤ 2^d) :
    ∃ L⊆P,P.card ≤ f^((2*q*(d+1))*(B+1))*L.card ∧
      ∃ p : Nat.Primes,primeRank p M L Finset.univ ≤ w := by
  classical
  let H (z : Finset X) := rk ℝ M z Finset.univ
  let m (p : Nat.Primes) (z : Finset X) := primeRank p M z Finset.univ
  let done (z : Finset X) := ∃ p : Nat.Primes,m p z ≤ w
  have hm : Monotone H := fun _ _ h ↦ rank_mono _ h Finset.Subset.rfl
  have mm : ∀ p,Monotone (m p) := fun _ _ _ h ↦ rank_mono _ h Finset.Subset.rfl
  exact terminal Finset.card H m done f q d B hf hq P limit hm mm
    (fun p z ↦ under_real M p z Finset.univ)
    (fun z sub pos ↦ pack z Finset.univ pos ((hm sub).trans limit)) (by
      intro z ongoing
      have hard (p : Nat.Primes) : w < m p z := Nat.lt_of_not_ge (fun le ↦ ongoing ⟨p,le⟩)
      obtain ⟨L,sub,density,p,hit⟩ := corners z hard
      exact ⟨L,sub,density,p,Nat.zero_lt_of_lt (hard p),hit⟩)

variable [Fintype X]

/-- The full set of row profiles, with an arbitrary prime packing bound. -/
theorem profiles_of_packing (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w d B : ℕ) (hf : 0<f) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 2^d)
    (pack : Packing M q d B) (corners : DensePrimeRowProfiles.Corners M f q w) :
    (rows M).card ≤ f^((2*q*(d+1))*(B+1))*2^w := by
  classical
  obtain ⟨P,send,inject,same⟩ := DenseRankRepresentatives.representatives (rowBits M)
  have rootSize : (rows M).card ≤ P.card := by
    have cover : rows M ⊆ P.image (rowBits M) := by
      intro z hz
      obtain ⟨x,hx⟩ := (mem_rows M z).mp hz
      exact Finset.mem_image.mpr ⟨(send x).val,(send x).property,(same x).trans hx⟩
    exact (Finset.card_le_card cover).trans Finset.card_image_le
  have limit : rk ℝ M P Finset.univ ≤ 2^d :=
    (IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ)) Subtype.val Subtype.val).trans rank
  obtain ⟨L,sub,density,p,low⟩ := row_terminal M f q w d B hf hq pack corners P limit
  have count := RowBranchProtocol.count_rank (ZMod p.val) M binary L
  have injOn : Set.InjOn (rowBits M) (L : Set X) := by
    intro x hx y hy equal
    exact congrArg Subtype.val (inject (a₁:=(⟨x,sub hx⟩ : P)) (a₂:=(⟨y,sub hy⟩ : P)) equal)
  rw [Finset.card_image_of_injOn injOn] at count
  exact rootSize.trans (density.trans
    (Nat.mul_le_mul_left _ (count.trans (Nat.pow_le_pow_right (by decide) low))))

/-- Under hereditary row drops, an explicit quadratic exponent controls
the total number of profiles. -/
theorem profiles_exact (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w d : ℕ) (hf : 0<f) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 2^d)
    (corners : DensePrimeRowProfiles.Corners M f q w) :
    (rows M).card ≤ f^((2*q*(d+1))*(2*q*d+1))*2^w :=
  profiles_of_packing M binary f q w d _ hf hq rank (packing M binary q d) corners

/-- The packing parameter can be chosen freely to optimize the exponent. -/
theorem profiles_weighted (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f q w d u : ℕ) (hf : 0<f) (hq : 0<q) (hu : 0<u)
    (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 2^d)
    (corners : DensePrimeRowProfiles.Corners M f q w) :
    (rows M).card ≤ f^((2*q*(d+1))*(2^u+(2*q*d)/u+1))*2^w :=
  profiles_of_packing M binary f q w d _ hf hq rank
    (fun U V ↦ DensePrimePopulation.section_card M binary U V q d u hu) corners

/-- Full-profile transmission yields an explicit one-way protocol. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (a q w d : ℕ) (hq : 0<q) (rank : (M.map (Int.castRingHom ℝ)).rank ≤ 2^d)
    (corners : DensePrimeRowProfiles.Corners M (2^a) q w) :
    ∃ p : Protocol X Y,p.cost ≤ a*((2*q*(d+1))*(2*q*d+1))+w+1 ∧ ∀ x y,p.eval x y=M x y := by
  apply TwoMessageProtocol.few_rows M binary
  simpa only [←pow_mul,←pow_add] using profiles_exact M binary (2^a) q w d (by positivity) hq rank corners

end LogRank.DensePrimeTerminal
