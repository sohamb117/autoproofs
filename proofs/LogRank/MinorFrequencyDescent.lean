import proofs.LogRank.BorderedMinorFrequency
import proofs.LogRank.SchurWindowRank
import proofs.LogRank.DensePrimeDescent

/-! An intrinsic rank-decreasing corner from minor counts, and a
protocol when this occurs throughout the restriction tree. -/

namespace LogRank.MinorFrequencyDescent

open Matrix Finset RankWidthDrop RankCutProtocol UniversalCompletion BorderedMinorFrequency

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [DecidableEq K]

/-- Conditioning on any nonempty family of invertible pivot windows
is allowed. Its size does not enter the communication cost. -/
theorem corner {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix X Y K)
    (A : Finset (Anchor I X Y)) (valid : A⊆good M) (available : A.Nonempty)
    (a d k : ℕ) (den : 0<d) (sparse : 8*a≤d)
    (mass : d*(∑ v∈A,extensions M v)≤a*(Fintype.card X*Fintype.card Y)*A.card)
    (budget : 16*a*(M.rank-Fintype.card I)≤k*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤2^(k+1)*L.card ∧ Fintype.card Y≤2*Q.card ∧
      (sectionMatrix M L Q).rank≤Fintype.card I := by
  obtain ⟨v,hv,few⟩ := select M A available a d mass
  have pivot := (mem_filter.mp (valid hv)).2
  let W := SchurWindowRank.residual M v.1 v.2
  have density : d*(∑ x,SparsePivotDescent.degree W x)≤a*(Fintype.card X*Fintype.card Y) := by
    rw [show (∑ x,SparsePivotDescent.degree W x)=extensions M v from support M v pivot]
    exact few
  have rank : W.rank=M.rank-Fintype.card I := SchurWindowRank.rank_residual M v.1 v.2 (isUnit_iff_ne_zero.mpr pivot)
  obtain ⟨L,Q,rows,cols,zero⟩ := SparsePivotExponent.corner W a d _ k den sparse density rank.le budget
  exact ⟨L,Q,rows,cols,SchurWindowRank.zero_rectangle M v.1 v.2
    (Subtype.val : L→X) (Subtype.val : Q→Y) (fun x y ↦ zero x.val x.property y.val y.property)⟩

/-- Each hard section may pick both the pivot dimension and the
counted family. Its conditional extension frequency bounds the cost. -/
def Local (M : Matrix X Y K) (k : ℕ) : Prop :=
  ∃ (t a d : ℕ) (A : Finset (Anchor (Fin t) X Y)), A⊆good M ∧ A.Nonempty ∧
    2*t≤M.rank ∧ 0<d ∧ 8*a≤d ∧
    d*(∑ v∈A,extensions M v)≤a*(Fintype.card X*Fintype.card Y)*A.card ∧
    16*a*(M.rank-t)≤k*d

omit [Fintype X] [Fintype Y] [DecidableEq K] in
private theorem lift {P : Finset X} {Q : Finset Y} (M : Matrix X Y K)
    (U : Finset P) (V : Finset Q) (t : ℕ) (localRank : (sectionMatrix (sectionMatrix M P Q) U V).rank≤t) :
    (sectionMatrix M (U.map (Function.Embedding.subtype (fun x ↦ x∈P)))
      (V.map (Function.Embedding.subtype (fun y ↦ y∈Q)))).rank≤t := by
  classical
  let l := Function.Embedding.subtype (fun x ↦ x∈P)
  let r := Function.Embedding.subtype (fun y ↦ y∈Q)
  have row (x : U.map l) : ∃ u:U,u.val.val=x.val := by
    obtain ⟨u,hu,e⟩ := mem_map.mp x.property
    exact ⟨⟨u,hu⟩,e⟩
  have col (y : V.map r) : ∃ v:V,v.val.val=y.val := by
    obtain ⟨v,hv,e⟩ := mem_map.mp y.property
    exact ⟨⟨v,hv⟩,e⟩
  choose f hf using row
  choose g hg using col
  have eqn : sectionMatrix M (U.map l) (V.map r)=
    (sectionMatrix (sectionMatrix M P Q) U V).submatrix f g := by
    ext x y
    change M x.val y.val=M (f x).val.val (g y).val.val
    rw [hf,hg]
  exact (eqn ▸ IntegerRankReduction.submatrix_le _ f g).trans localRank

/-- A section has a half-rank corner of the prescribed side densities. -/
def Half (M : Matrix X Y K) (k : ℕ) : Prop :=
  ∃ U : Finset X,∃ V : Finset Y,Fintype.card X≤2^(k+1)*U.card ∧ Fintype.card Y≤2*V.card ∧
    2*(sectionMatrix M U V).rank≤M.rank

theorem of_terminals_at (K : Type*) [Field K] [DecidableEq K]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (w k d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),w+1<rk K M P Q →
      Works M P Q (k+2) ∨ Half (sectionMatrix (M.map (Int.castRingHom K)) P Q) k) :
    ∃ p : Protocol X Y,p.cost≤8*(k+d+3)*(d+1)+(w+2) ∧ ∀ x y,p.eval x y=M x y := by
  classical
  let R := M.map (Int.castRingHom K)
  have corners : DenseFieldCorners.Corners (fun _ : Unit ↦ K) M (2^(k+2)) 2 (w+1) := by
    intro P Q hard
    rcases localData P Q (hard ()) with done | step
    · obtain ⟨L,hL,S,hS,area,one⟩ := DensePrimeDescent.terminal_corner M P Q (k+2) done
      have le : rk K M L S≤rk ℝ M L S := IntegerRankReduction.cast_rank_le (sectionMatrix M L S) K ℝ
      have more := hard ()
      change w+1<rk K M P Q at more
      exact ⟨L,hL,S,hS,area,(),by change 2*rk K M L S≤(2-1)*rk K M P Q; omega⟩
    obtain ⟨U,V,rows,cols,low⟩ := step
    let l := Function.Embedding.subtype (fun x ↦ x∈P)
    let r := Function.Embedding.subtype (fun y ↦ y∈Q)
    refine ⟨U.map l,?_,V.map r,?_,?_,(),?_⟩
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact u.property
    · intro y hy
      obtain ⟨v,_,rfl⟩ := mem_map.mp hy
      exact v.property
    · rw [Fintype.card_coe] at rows cols
      simp only [card_map]
      exact (Nat.mul_le_mul rows cols).trans_eq (by rw [show k+2=(k+1)+1 by omega,pow_succ]; ring)
    · have le := lift R U V _ (le_refl _)
      change 2*(sectionMatrix R (U.map l) (V.map r)).rank≤(2-1)*(sectionMatrix R P Q).rank
      change 2*(sectionMatrix (sectionMatrix R P Q) U V).rank≤(sectionMatrix R P Q).rank at low
      simpa using (Nat.mul_le_mul_left 2 le).trans low
  obtain ⟨p,cost,correct⟩ := DenseFieldCorners.real_rank_protocol (fun _ : Unit ↦ K) M binary
    (k+2) 2 (w+1) d (by decide) rank corners
  refine ⟨p,cost.trans_eq ?_,correct⟩
  simp only [Fintype.card_unit]
  ring

theorem of_terminals (K : Type*) [Field K] [DecidableEq K]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (k d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk K M P Q →
      Works M P Q (k+2) ∨ Half (sectionMatrix (M.map (Int.castRingHom K)) P Q) k) :
    ∃ p : Protocol X Y,p.cost≤8*(k+d+3)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  simpa only [Nat.zero_add] using of_terminals_at K M binary 0 k d rank localData

theorem of_corners (K : Type*) [Field K] [DecidableEq K]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (k d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk K M P Q →
      Half (sectionMatrix (M.map (Int.castRingHom K)) P Q) k) :
    ∃ p : Protocol X Y,p.cost≤8*(k+d+3)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y :=
  of_terminals K M binary k d rank (fun P Q hard ↦ Or.inr (localData P Q hard))

theorem protocol (K : Type*) [Field K] [DecidableEq K]
    (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (k d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk K M P Q →
      Local (sectionMatrix (M.map (Int.castRingHom K)) P Q) k) :
    ∃ p : Protocol X Y,p.cost≤8*(k+d+3)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  apply of_corners K M binary k d rank
  intro P Q hard
  obtain ⟨t,a,d,A,ok,avail,half,pos,thin,mass,budget⟩ := localData P Q hard
  obtain ⟨U,V,rows,cols,low⟩ := corner _ A ok avail a d k pos thin mass (by simpa using budget)
  exact ⟨U,V,rows,cols,(Nat.mul_le_mul_left 2 (by simpa using low : _≤t)).trans half⟩

end LogRank.MinorFrequencyDescent
