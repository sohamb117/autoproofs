import proofs.LogRank.SparseSupportRank
import proofs.LogRank.ZeroIncidenceDescent

/-! Sparse support and ordinary rank imply a zero rectangle over any field.
The basis selection pays the Hamming volume; the remaining rank-k descent
costs at most 4^k on the rows. -/

namespace LogRank.SparseSupportZero

open Finset Matrix RankCutProtocol BasisErrorPatterns

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Field K] [DecidableEq K]

/-- If support density is at most a/d and 8as ≤ (k+1)d, a zero rectangle
keeps at least one eighth of the columns and one in 4^(k+1)·V(s,k) rows. -/
theorem corner (M : Matrix X Y K) (s k a d : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (rank : M.rank≤s)
    (mean : d*(∑ x,∑ y,if M x y=0 then (0:ℕ) else 1) ≤ a*(Fintype.card X*Fintype.card Y))
    (budget : 8*a*s≤(k+1)*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤4^(k+1)*volume s k*L.card ∧
      Fintype.card Y≤8*Q.card ∧ ∀ x∈L,∀ y∈Q,M x y=0 := by
  classical
  obtain ⟨P,G,pMass,gMass,low,zeros⟩ := SparseBasisZeroCorner.support_rank_corner M s k a d pos sparse rank mean budget
  let A := sectionMatrix M P G
  have half (x : P) : Fintype.card G ≤ 2*(univ.filter (fun y : G ↦ A x y=0)).card := by
    let S := univ.filter (fun y : G ↦ A x y=0)
    let emb : G ↪ Y := Function.Embedding.subtype _
    have same : S.map emb = G.filter (fun y ↦ M x.val y=0) := by
      ext y
      constructor
      · intro h
        obtain ⟨u,hu,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨u.property,(mem_filter.mp hu).2⟩
      · intro h
        obtain ⟨inside,entry⟩ := mem_filter.mp h
        exact mem_map.mpr ⟨⟨y,inside⟩,mem_filter.mpr ⟨mem_univ _,entry⟩,rfl⟩
    have bound := zeros x.val x.property
    rw [← same,card_map] at bound
    simpa only [Fintype.card_coe] using bound
  obtain ⟨L,Q,rows,cols,allzero⟩ := ZeroIncidenceDescent.rectangle A half k low
  let eX : P ↪ X := Function.Embedding.subtype _
  let eY : G ↪ Y := Function.Embedding.subtype _
  rw [Fintype.card_coe] at rows cols
  refine ⟨L.map eX,Q.map eY,?_,?_,?_⟩
  · rw [card_map]
    calc
      _ ≤ 4*volume s k*P.card := pMass
      _ ≤ 4*volume s k*(4^k*L.card) := Nat.mul_le_mul_left _ rows
      _ = _ := by rw [pow_succ]; ring
  · rw [card_map]
    omega
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact allzero u hu v hv

end LogRank.SparseSupportZero
