import proofs.LogRank.DenseRankWindows
import proofs.LogRank.ProtocolRectangle
import proofs.LogRank.DensePrimeProtocol

/-! Nested dense corners with a rank drop in a changing characteristic
give one dense corner with a rank drop in the ambient characteristic.
The prime-indexed version uses the arithmetic packing theorem externally. -/

namespace LogRank.DensePrimeDescent

open Matrix RankCutProtocol RankWidthDrop DenseRankWindows UniversalCompletion

variable {X Y I : Type*} [DecidableEq I]

/-- In one ambient rank window, nesting at most g(Bd+1) corners reaches
the next window or a terminal rectangle. Only the number of deficient
indices present simultaneously at its endpoint is bounded. -/
theorem nested (H : Finset X → Finset Y → ℕ) (m : I → Finset X → Finset Y → ℕ)
    (done : Finset X → Finset Y → Prop) (f g B d : ℕ) (hf : 0<f) (hg : 0<g)
    (hm : ∀ {L P : Finset X} {S Q : Finset Y}, L⊆P → S⊆Q → H L S ≤ H P Q)
    (mm : ∀ i {L P : Finset X} {S Q : Finset Y}, L⊆P → S⊆Q → m i L S ≤ m i P Q)
    (under : ∀ i P Q,m i P Q ≤ H P Q) (zero : ∀ i P Q,m i P Q=0 → done P Q)
    (corners : ∀ P Q, done P Q ∨ ∃ L⊆P, ∃ S⊆Q, P.card*Q.card ≤ f*(L.card*S.card) ∧
      ∃ i, g*m i L S ≤ (g-1)*m i P Q)
    (packing : Packed H m g d B) (P : Finset X) (Q : Finset Y) (limit : H P Q ≤ 2^d) :
    ∃ L⊆P, ∃ S⊆Q, P.card*Q.card ≤ f^(g*(B*d+1))*(L.card*S.card) ∧
      ((2*g)*H L S ≤ (2*g-1)*H P Q ∨ done L S) := by
  classical
  let R := H P Q
  let weight (E : Finset I) (U : Finset X) (V : Finset Y) := balance R B E (fun i ↦ m i U V)
  have rec (t j : ℕ) (time : j+t=g*(B*d+1)) :
      ∀ (E : Finset I) (U : Finset X) (V : Finset Y), H U V ≤ R →
      (∀ i∈E,g*m i U V ≤ (g-1)*R) → weight E U V ≤ cap g (B*d) j →
      ∃ L⊆U, ∃ S⊆V, U.card*V.card ≤ f^t*(L.card*S.card) ∧
        ((2*g)*H L S ≤ (2*g-1)*R ∨ done L S) := by
    intro E U V root old budget
    have stop (hit : (2*g)*H U V ≤ (2*g-1)*R ∨ done U V) :
        ∃ L⊆U, ∃ S⊆V, U.card*V.card ≤ f^t*(L.card*S.card) ∧
          ((2*g)*H L S ≤ (2*g-1)*R ∨ done L S) :=
      ⟨U,Finset.Subset.rfl,V,Finset.Subset.rfl,Nat.le_mul_of_pos_left _ (pow_pos hf _),hit⟩
    induction t generalizing j E U V with
    | zero =>
      simp only [Nat.add_zero] at time
      rw [time,cap_zero g (B*d) hg] at budget
      have ex : ∃ i∈E,m i U V=0 := by
        by_contra! no
        have pos1 : 0<(max 1 R)^(B-E.card) := pow_pos (lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left ..)) _
        have pos2 := Finset.prod_pos (s:=E) (fun i hi ↦ Nat.pos_of_ne_zero (no i hi))
        exact (Nat.not_lt_of_ge budget) (Nat.mul_pos pos1 pos2)
      obtain ⟨i,_,equal⟩ := ex
      exact stop (.inr (zero i U V equal))
    | succ t ih =>
      by_cases reached : (2*g)*H U V ≤ (2*g-1)*R
      · exact stop (.inl reached)
      rcases corners U V with finish|⟨L,hL,S,hS,dense,i,hit⟩
      · exact stop (.inr finish)
      have fits := (hm hL hS).trans root
      have liftArea {A : Finset X} {D : Finset Y}
          (bound : L.card*S.card ≤ f^t*(A.card*D.card)) :
          U.card*V.card ≤ f^(t+1)*(A.card*D.card) := by
        simpa only [pow_succ',Nat.mul_assoc] using dense.trans (Nat.mul_le_mul_left f bound)
      by_cases entered : (2*g)*H L S ≤ (2*g-1)*R
      · exact ⟨L,hL,S,hS,liftArea (Nat.le_mul_of_pos_left _ (pow_pos hf _)),Or.inl entered⟩
      have keep (k : I) (hk : k∈insert i E) : g*m k L S ≤ (g-1)*R := by
        rcases Finset.mem_insert.mp hk with rfl|mem
        · exact hit.trans (Nat.mul_le_mul_left _ ((under k U V).trans root))
        · exact (Nat.mul_le_mul_left _ (mm k hL hS)).trans (old k mem)
      have room := packing R limit L S fits (Nat.lt_of_not_ge entered) (insert i E) keep
      have smaller := add_index R B g E (fun k ↦ m k U V) (fun k ↦ m k L S) i
        (fun k ↦ mm k hL hS) ((under i U V).trans root) hit room
      obtain ⟨A,hA,D,hD,bound,result⟩ := ih (j+1) (by omega) (insert i E) L S fits keep
        (less_cap g (B*d) j _ _ hg budget smaller)
        (fun yes ↦ ⟨L,Finset.Subset.rfl,S,Finset.Subset.rfl,Nat.le_mul_of_pos_left _ (pow_pos hf _),yes⟩)
      exact ⟨A,hA.trans hL,D,hD.trans hS,liftArea bound,result⟩
  apply rec (g*(B*d+1)) 0 (by omega) ∅ P Q (Nat.le_refl _) (by simp)
  change balance R B ∅ (fun i ↦ m i P Q) ≤ 2^(B*d)
  have bound : max 1 R ≤ 2^d := max_le Nat.one_le_two_pow limit
  simpa [balance,pow_mul,Nat.mul_comm B d] using Nat.pow_le_pow_left bound B

variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
private theorem monochrome_rank (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (c : ℤ)
    (mono : ∀ x ∈ P, ∀ y ∈ Q,M x y=c) : rk ℝ M P Q ≤ 1 := by
  let A : Matrix P Unit ℝ := fun _ _ ↦ 1
  let B : Matrix Unit Q ℝ := fun _ _ ↦ (c:ℝ)
  have factor : sectionMatrix (M.map (Int.castRingHom ℝ)) P Q=A*B := by
    ext x y
    change (M x.val y.val : ℝ) = _
    rw [mono _ x.property _ y.property]
    simp [A,B,Matrix.mul_apply]
  change (sectionMatrix (M.map (Int.castRingHom ℝ)) P Q).rank ≤ 1
  rw [factor]
  exact (Matrix.rank_mul_le_left ..).trans (A.rank_le_card_width.trans (by simp))

omit [Fintype X] [Fintype Y] in
private theorem terminal_corner (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y)
    (c : ℕ) (work : Works M P Q c) :
    ∃ L⊆P, ∃ S⊆Q, P.card*Q.card ≤ 2^c*(L.card*S.card) ∧ rk ℝ M L S ≤ 1 := by
  classical
  by_cases rows : P.Nonempty
  · by_cases cols : Q.Nonempty
    · obtain ⟨p,hp,ev⟩ := work
      let liftX (x : X) : P := if hx : x∈P then ⟨x,hx⟩ else ⟨rows.choose,rows.choose_spec⟩
      let liftY (y : Y) : Q := if hy : y∈Q then ⟨y,hy⟩ else ⟨cols.choose,cols.choose_spec⟩
      let q := p.restrict liftX liftY
      obtain ⟨L,hL,S,hS,k,mono,dense⟩ := q.rectangle P Q
      have hq : q.cost ≤ c := by simpa only [q,Protocol.cost_restrict] using hp
      refine ⟨L,hL,S,hS,dense.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)),?_⟩
      apply monochrome_rank M L S k
      intro x hx y hy
      have h := mono x hx y hy
      rw [show q.eval x y=p.eval (liftX x) (liftY y) from Protocol.eval_restrict ..,ev] at h
      simpa [sectionMatrix,Matrix.submatrix,liftX,liftY,hL hx,hS hy] using h
    · have e := Finset.not_nonempty_iff_eq_empty.mp cols
      exact ⟨P,Finset.Subset.rfl,Q,Finset.Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
        monochrome_rank M P Q 0 (fun _ _ y hy ↦ False.elim (by simp [e] at hy))⟩
  · have e := Finset.not_nonempty_iff_eq_empty.mp rows
    exact ⟨P,Finset.Subset.rfl,Q,Finset.Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      monochrome_rank M P Q 0 (fun x hx _ _ ↦ False.elim (by simp [e] at hx))⟩

variable (F : I → Type*) [∀ i,Field (F i)]

omit [Fintype X] [Fintype Y] in
/-- A dense drop in a changing field implies one dense drop in real rank.
The factor 2^(w+1) allows descent to stop at rank at most w in any field. -/
theorem real_corner (M : Matrix X Y ℤ) (binary : ∀ x y, M x y=0 ∨ M x y=1)
    (f g B d w : ℕ) (hf : 0<f) (hg : 0<g)
    (corners : ∀ P Q, (∀ i,w<rk (F i) M P Q) →
      ∃ L⊆P, ∃ S⊆Q, P.card*Q.card ≤ f*(L.card*S.card) ∧
        ∃ i,g*rk (F i) M L S ≤ (g-1)*rk (F i) M P Q)
    (packing : Packed (rk ℝ M) (fun i ↦ rk (F i) M) g d B)
    (P : Finset X) (Q : Finset Y) (limit : rk ℝ M P Q ≤ 2^d) (nontrivial : 2 ≤ rk ℝ M P Q) :
    ∃ L⊆P, ∃ S⊆Q, P.card*Q.card ≤ (f^(g*(B*d+1))*2^(w+1))*(L.card*S.card) ∧
      (2*g)*rk ℝ M L S ≤ (2*g-1)*rk ℝ M P Q := by
  classical
  let done (L : Finset X) (S : Finset Y) := ∃ i,rk (F i) M L S ≤ w
  have zero (i : I) (L : Finset X) (S : Finset Y) (hit : rk (F i) M L S=0) :
      done L S := ⟨i,hit.trans_le (Nat.zero_le _)⟩
  have advance (L : Finset X) (S : Finset Y) : done L S ∨ ∃ A⊆L, ∃ D⊆S,
      L.card*S.card ≤ f*(A.card*D.card) ∧ ∃ i,g*rk (F i) M A D ≤ (g-1)*rk (F i) M L S := by
    by_cases h : done L S
    · exact Or.inl h
    · exact Or.inr (corners L S (fun i ↦ Nat.lt_of_not_ge (fun low ↦ h ⟨i,low⟩)))
  have under (i : I) (L : Finset X) (S : Finset Y) : rk (F i) M L S ≤ rk ℝ M L S :=
    IntegerRankReduction.cast_rank_le (sectionMatrix M L S) (F i) ℝ
  obtain ⟨U,hU,V,hV,dense,drop|finish⟩ := nested (rk ℝ M) (fun i ↦ rk (F i) M)
    done f g B d hf hg (fun a b ↦ rank_mono _ a b) (fun i {_ _ _ _} a b ↦ rank_mono _ a b)
    under zero advance packing P Q limit
  · refine ⟨U,hU,V,hV,?_,drop⟩
    exact dense.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  · obtain ⟨i,low⟩ := finish
    obtain ⟨L,hL,S,hS,terminal,one⟩ := terminal_corner M U V (w+1)
      (cheap (F i) M binary U V _ (Nat.succ_le_succ low))
    refine ⟨L,hL.trans hU,S,hS.trans hV,?_,?_⟩
    · simpa only [Nat.mul_assoc] using dense.trans (Nat.mul_le_mul_left _ terminal)
    · have lower := Nat.mul_le_mul_left (2*g-1) nontrivial
      have upper := Nat.mul_le_mul_left (2*g) one
      omega

omit [Fintype X] [Fintype Y] in
/-- Without a supplied field menu or packing certificate, adaptively chosen
prime-field drops imply a dense real-rank drop on a single subrectangle. -/
theorem prime_real_corner (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (f g d w : ℕ) (hf : 0<f) (hg : 0<g) (corners : DensePrimeProtocol.Corners M f g w)
    (P : Finset X) (Q : Finset Y) (limit : rk ℝ M P Q ≤ 2^d) (nontrivial : 2 ≤ rk ℝ M P Q) :
    ∃ L⊆P, ∃ S⊆Q, P.card*Q.card ≤ (f^(g*((2*g*d)*d+1))*2^(w+1))*(L.card*S.card) ∧
      (2*g)*rk ℝ M L S ≤ (2*g-1)*rk ℝ M P Q := by
  letI (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
  exact real_corner (fun p : Nat.Primes ↦ ZMod p.val) M binary f g (2*g*d) d w hf hg corners
    (DensePrimeProtocol.packed M binary g d hg) P Q limit nontrivial

end LogRank.DensePrimeDescent
