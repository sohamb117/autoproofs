import proofs.LogRank.ResidualCoverProtocol

/-! Hereditary sparse-residual certificates imply an exact public
protocol. Each restriction may choose its own integral block tables. -/

namespace LogRank.ResidualCoverDescent

open Finset Matrix UniversalCompletion RankCutProtocol RankWidthDrop IntegerVarianceFloor

variable {X Y : Type*} [Fintype X] [Fintype Y]

def Mono (M : Matrix X Y ℤ) (f : ℕ) : Prop :=
  ∃ U : Finset X,∃ V : Finset Y,∃ v : ℤ,(∀ x∈U,∀ y∈V,M x y=v) ∧
    Fintype.card X*Fintype.card Y≤f*(U.card*V.card)

/-- Lift monochromatic rectangles on restricted input subtypes into
the ordinary real-rank descent theorem. -/
theorem of_mono (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (a d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk ℝ M P Q → Mono (sectionMatrix M P Q) (2^a)) :
    ∃ p : Protocol X Y,p.cost≤8*(a+d+1)*(d+1)+2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  have corners : DenseFieldCorners.Corners (fun _ : Unit ↦ ℝ) M (2^a) 2 1 := by
    intro P Q difficult
    have hard := difficult ()
    obtain ⟨U,V,v,constant,area⟩ := localData P Q hard
    let l := Function.Embedding.subtype (fun x ↦ x∈P)
    let r := Function.Embedding.subtype (fun y ↦ y∈Q)
    refine ⟨U.map l,?_,V.map r,?_,?_,(),?_⟩
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact u.property
    · intro y hy
      obtain ⟨u,_,rfl⟩ := mem_map.mp hy
      exact u.property
    · simpa only [Fintype.card_coe,card_map] using area
    · have one : rk ℝ M (U.map l) (V.map r)≤1 := by
        apply CovarianceDescent.rank_one
        intro y hy x hx z hz
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        obtain ⟨k,hk,rfl⟩ := mem_map.mp hz
        exact congrArg (Int.castRingHom ℝ) ((constant i hi j hj).trans (constant k hk j hj).symm)
      change 1<rk ℝ M P Q at hard
      change 2*rk ℝ M (U.map l) (V.map r)≤(2-1)*rk ℝ M P Q
      omega
  obtain ⟨p,cost,ev⟩ := DenseFieldCorners.real_rank_protocol (fun _ : Unit ↦ ℝ) M binary
    a 2 1 d (by decide) rank corners
  refine ⟨p,cost.trans_eq ?_,ev⟩
  simp
  ring

/-- Rectangles need only receive local covariance tables at nonterminal
real rank. Alphabet size and the number of blocks enter through their
product. -/
def Certificate (M : Matrix X Y ℤ) (h : ℕ) : Prop :=
  ∃ (b t B : ℕ) (pat : Fin b→X→Fin t) (H : Fin b→Fin t→Y→ℤ) (offset : Y→ℤ),
    b*t+1≤2^h ∧ (∀ x y,M x y=offset y+∑ i,H i (pat i x) y) ∧
    2*(∑ y,2*((∑ i,gap (fun x ↦ H i (pat i x) y))-gap (fun x ↦ M x y)))≤(B:ℤ)*Fintype.card Y ∧
    2*(b*t)*(B/Fintype.card X)≤Fintype.card X

theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1) (h d : ℕ)
    (rank : (M.map (Int.castRingHom ℝ)).rank+1≤2^d)
    (localData : ∀ (P : Finset X) (Q : Finset Y),1<rk ℝ M P Q → Certificate (sectionMatrix M P Q) h) :
    ∃ p : Protocol X Y,p.cost≤8*(ResidualCoverProtocol.coverBits h+2+d+1)*(d+1)+2 ∧
      ∀ x y,p.eval x y=M x y := by
  apply of_mono M binary _ d rank
  intro P Q hard
  let A := sectionMatrix M P Q
  have rowCount : 0<Fintype.card P := by
    have size := (A.map (Int.castRingHom ℝ)).rank_le_card_height
    change 1<(A.map (Int.castRingHom ℝ)).rank at hard
    omega
  letI : Nonempty P := Fintype.card_pos_iff.mp rowCount
  obtain ⟨b,t,B,pat,H,offset,labels,decomp,average,budget⟩ := localData P Q hard
  exact ResidualCoverProtocol.monochrome A pat H offset (fun x y ↦ binary x.val y.val) decomp B h
    (by simpa using labels) average (by simpa using budget)

end LogRank.ResidualCoverDescent
