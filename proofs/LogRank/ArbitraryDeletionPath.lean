import proofs.LogRank.BatchMassProtocol
import proofs.LogRank.OneSidedIncidence

/-! Deleting arbitrary labels in bounded batches. A player whose input
belongs to a discarded batch can name the label using the batch index
agreed in advance and the label's position within that batch. -/

namespace LogRank.ArbitraryDeletionPath

open Finset Matrix RankCutProtocol BatchMassProtocol

private theorem stage {I : Type*} [DecidableEq I] (P H : Finset I) (keep : H⊆P)
    (t m : ℕ) (cap : (P \ H).card≤(t+1)*m) :
    ∃ A⊆P, H⊆A ∧ (P \ A).card≤m ∧ (A \ H).card≤t*m := by
  let S := P \ H
  obtain ⟨E,sub,size⟩ := exists_subset_card_eq (s:=S) (Nat.sub_le S.card (t*m))
  have inP : E⊆P := sub.trans sdiff_subset
  refine ⟨P \ E,sdiff_subset,?_,?_,?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨keep hx,fun he ↦ (mem_sdiff.mp (sub he)).2 hx⟩
  · rw [sdiff_sdiff_eq_self inP,size]
    change (P \ H).card-t*m≤m
    rw [Nat.succ_mul] at cap
    omega
  · have reorder : (P \ E) \ H = S \ E := by
      ext x
      simp only [S,mem_sdiff]
      tauto
    rw [reorder,card_sdiff sub,size]
    omega

/-- Delete prescribed sets of up to t times 2^a row labels and as many
column labels. Every discarded slab has a protocol with at most a+1 bits. -/
theorem path {X Y : Type*} [DecidableEq X] [DecidableEq Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) (P : Finset X) (Q : Finset Y)
    (H : Finset X) (U : Finset Y) (a t b : ℕ) (budget : a+1≤b)
    (keepRows : H⊆P) (keepCols : U⊆Q)
    (rows : (P \ H).card≤t*2^a) (cols : (Q \ U).card≤t*2^a) :
    ExitPath M b P Q H U t := by
  induction t generalizing P Q with
  | zero =>
    have rowEq : H=P := Subset.antisymm keepRows
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using rows))))
    have colEq : U=Q := Subset.antisymm keepCols
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using cols))))
    subst P Q
    exact .done H U
  | succ t ih =>
    obtain ⟨A,inP,keepA,fewRows,rowTail⟩ := stage P H keepRows t (2^a) rows
    obtain ⟨B,inQ,keepB,fewCols,colTail⟩ := stage Q U keepCols t (2^a) cols
    refine .cut inP inQ ?_ ?_ (ih A B keepA keepB rowTail colTail)
    · obtain ⟨p,cost,ok⟩ := OneSidedIncidence.works_of_column_count M.transpose
        (fun y x ↦ binary x y) Q (P \ A) a fewRows
      exact ⟨ResidueProtocol.swap p,by simpa only [ResidueProtocol.swap_cost] using cost.trans budget,
        fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ok y x)⟩
    · obtain ⟨p,cost,ok⟩ := OneSidedIncidence.works_of_column_count M binary P (Q \ B) a fewCols
      exact ⟨p,cost.trans budget,ok⟩

end LogRank.ArbitraryDeletionPath
