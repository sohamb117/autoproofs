import proofs.LogRank.AffineLineMatrix

/-! Singleton masks in the opposite family recover every bit of a mask
on one fixed line. This gives one-way communication lower bounds in
both directions. -/

namespace LogRank.AffineLineProfiles

open AffineLineMatrix XorCoverProtocol

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem side_profiles (A B : Finset (Line F)) (line : A)
    (cover : ∀ z,∃ l∈B,z∈support l) : 2^(Fintype.card F) ≤ (rows (matrix A B)).card := by
  classical
  let enc (b : F→Bool) : rows (matrix A B) :=
    ⟨rowBits (matrix A B) (line,b),(mem_rows ..).mpr ⟨(line,b),rfl⟩⟩
  have inj : Function.Injective enc := by
    intro b c equal
    funext u
    let z := slots A line u
    obtain ⟨y,point⟩ := singleton_word B z (cover z)
    have probe (s : F→Bool) : rowBits (matrix A B) (line,s) y = if s u=true then 1 else 0 := by
      have mem : z∈selected A (line,s) ↔ s u=true := by
        change slots A line u ∈ (Finset.univ.filter (fun v ↦ s v=true)).map (slots A line) ↔ _
        simp
      by_cases bit : s u=true
      · simp [rowBits,matrix,point,Finset.inter_singleton_of_mem (mem.mpr bit),bit]
      · simp [rowBits,matrix,point,Finset.inter_singleton_of_not_mem (fun h ↦ bit (mem.mp h)),bit]
    have same := congrFun (congrArg Subtype.val equal) y
    change rowBits (matrix A B) (line,b) y=rowBits (matrix A B) (line,c) y at same
    rw [probe,probe] at same
    cases hb : b u <;> cases hc : c u <;> simp_all
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using Fintype.card_le_of_injective enc inj

/-- A single line on each side produces all 2^m different full profiles.
The other side supplies the singleton probes. -/
theorem both_profiles (A B : Finset (Line F))
    (ca : ∀ z,∃ l∈A,z∈support l) (cb : ∀ z,∃ l∈B,z∈support l) :
    2^(Fintype.card F) ≤ (rows (matrix A B)).card ∧
    2^(Fintype.card F) ≤ (rows (matrix A B).transpose).card := by
  classical
  obtain ⟨a,ha,_⟩ := ca (0,0)
  obtain ⟨b,hb,_⟩ := cb (0,0)
  have swap : (matrix A B).transpose=matrix B A := by
    ext x y
    simp [Matrix.transpose_apply,matrix,Finset.inter_comm]
  exact ⟨side_profiles A B ⟨a,ha⟩ cb,by rw [swap]; exact side_profiles B A ⟨b,hb⟩ ca⟩

private theorem labels {X Y : Type*} [Fintype X] (M : Matrix X Y ℤ) (d : ℕ)
    (send : X→Fin d→Bool) (read : (Fin d→Bool)→Y→ℤ) (ok : ∀ x y,read (send x) y=M x y) :
    (rows M).card≤2^d := by
  classical
  let profile (b : Fin d→Bool) : Row Y := fun y ↦ (read b y:Bit)
  have sub : rows M ⊆ Finset.univ.image profile := by
    intro s hs
    obtain ⟨x,rfl⟩ := (mem_rows M s).mp hs
    exact Finset.mem_image.mpr ⟨send x,Finset.mem_univ _,by funext y; simp [profile,ok,rowBits]⟩
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

/-- In either one-way direction, any fixed-width message permitting
correct decoding of the output uses at least m bits. -/
theorem one_way_lower (A B : Finset (Line F))
    (ca : ∀ z,∃ l∈A,z∈support l) (cb : ∀ z,∃ l∈B,z∈support l) (d : ℕ)
    (code : (∃ (send : Word F A→Fin d→Bool) (read : (Fin d→Bool)→Word F B→ℤ),
      ∀ x y,read (send x) y=matrix A B x y) ∨
      (∃ (send : Word F B→Fin d→Bool) (read : (Fin d→Bool)→Word F A→ℤ),
      ∀ y x,read (send y) x=matrix A B x y)) : Fintype.card F≤d := by
  have both := both_profiles A B ca cb
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rcases code with ⟨s,r,ok⟩|⟨s,r,ok⟩
  · exact both.1.trans (labels (matrix A B) d s r ok)
  · exact both.2.trans (labels (matrix A B).transpose d s r ok)

end LogRank.AffineLineProfiles
