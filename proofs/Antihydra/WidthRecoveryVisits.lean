import proofs.Antihydra.SeedMillion

namespace Antihydra.WidthRecoveryVisits

open private block128 endpoint128 from proofs.Antihydra.SeedMillion
open private add_steps from proofs.Antihydra.PrefixCertificate

/-- Genuine queue width at an offset from the million-round checkpoint. -/
def width (offset : ℕ) : ℤ := credit (1048576+offset) 8+1

def Eligible (w : ℤ) : Prop := 500000≤w ∧ w≤522585

/-- The first strictly positive delay at which the original width is regained or exceeded. -/
def LeastReturn (offset delay : ℕ) : Prop :=
  0<delay ∧ width offset≤width (offset+delay) ∧
    ∀ j, 0<j → j<delay → width (offset+j)<width offset

/-- Each row records the offset, the observed width and the first return delay. -/
def visits : List (ℕ × ℤ × ℕ) :=
  [(0,522585,1),  (21,522585,3), (22,522584,2), (23,522583,1),
   (24,522585,20),(25,522584,18),(26,522583,6), (27,522582,5),
   (28,522581,3), (29,522580,2), (30,522579,1), (31,522581,1),
   (32,522583,3), (33,522582,2), (34,522581,1), (35,522583,8),
   (36,522582,6), (37,522581,3), (38,522580,2), (39,522579,1),
   (40,522581,2), (41,522580,1), (42,522582,1), (43,522584,1)]

private def localWidth (i : ℕ) : ℤ := 522585+credit i 411980192632

private theorem width_local {i : ℕ} (hi : i≤44) : width i=localWidth i := by
  have residue : endpoint128%2^44=411980192632 := by decide +kernel
  have decomp : endpoint128=411980192632+2^i*(2^(44-i)*(endpoint128/2^44)) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show i+(44-i)=44 by omega,←residue,Nat.mod_add_div]
  have same := (congrArg (credit i) decomp).trans (lift i 411980192632 _).2
  have transfer := (add_steps 1048576 i 8).2
  rw [SeedMillion.summary.2,block128.1,same] at transfer
  unfold width localWidth
  omega

set_option maxHeartbeats 0 in
private theorem checked_offsets :
    ∀ i : Fin 44, (500000≤localWidth i ∧ localWidth i≤522585) ↔ i.val∈visits.map Prod.fst := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checked_rows :
    ∀ row ∈ visits,
      row.1<44 ∧ row.1+row.2.2≤44 ∧ localWidth row.1=row.2.1 ∧ 0<row.2.2 ∧
      localWidth row.1≤localWidth (row.1+row.2.2) ∧
      ∀ j : Fin row.2.2, 0<j.val → localWidth (row.1+j.val)<localWidth row.1 := by
  decide +kernel

/-- Every eligible visit before offset 44 occurs in the list, and every listed
    offset is eligible. Offset zero is included. -/
theorem early_iff {i : ℕ} (hi : i<44) :
    Eligible (width i) ↔ i∈visits.map Prod.fst := by
  rw [width_local (by omega)]
  exact checked_offsets ⟨i,hi⟩

/-- Each listed delay recovers at its endpoint; every earlier positive delay
    stays strictly below the width at the initial visit. -/
theorem row_spec {i d : ℕ} {w : ℤ} (row : (i,w,d)∈visits) :
    i<44 ∧ i+d≤44 ∧ width i=w ∧ LeastReturn i d := by
  obtain ⟨hi,stop,hwidth,pos,endWidth,earlier⟩ := checked_rows _ row
  change i<44 at hi
  change i+d≤44 at stop
  refine ⟨hi,stop,(width_local (by omega)).trans hwidth,pos,?_,?_⟩
  · rw [width_local (by omega),width_local stop]
    exact endWidth
  · intro j hj small
    rw [width_local (by omega),width_local (by omega)]
    exact earlier ⟨j,small⟩ hj

private theorem unique_return {i a b : ℕ} (ha : LeastReturn i a) (hb : LeastReturn i b) :
    a=b := by
  rcases Nat.lt_trichotomy a b with ab | eq | ba
  · exact False.elim ((Int.not_lt.mpr ha.2.1) (hb.2.2 _ ha.1 ab))
  · exact eq
  · exact False.elim ((Int.not_lt.mpr hb.2.1) (ha.2.2 _ hb.1 ba))

/-- The table exactly characterizes all three fields on the genuine orbit. -/
theorem exact_table {i d : ℕ} {w : ℤ} (hi : i<44) :
    (i,w,d)∈visits ↔ Eligible (width i) ∧ width i=w ∧ LeastReturn i d := by
  constructor
  · intro row
    have member : i∈visits.map Prod.fst := List.mem_map.mpr ⟨(i,w,d),row,rfl⟩
    obtain ⟨_,_,eq,first⟩ := row_spec row
    exact ⟨(early_iff hi).mpr member,eq,first⟩
  · rintro ⟨elig,hw,first⟩
    obtain ⟨⟨k,v,j⟩,row,eq⟩ := List.mem_map.mp ((early_iff hi).mp elig)
    change k=i at eq
    subst k
    obtain ⟨_,_,hv,hj⟩ := row_spec row
    have vw : v=w := hv.symm.trans hw
    have jd : j=d := unique_return hj first
    simpa only [vw,jd] using row

/-- The 24 different offsets cover seven widths. The twenty-round delay really
    occurs at offset 24, and bounds all reported delays. -/
theorem statistics :
    visits.length=24 ∧ (visits.map Prod.fst).Nodup ∧
    ((visits.map (fun row => row.2.1)).eraseDups).length=7 ∧
    (∀ row∈visits, 522579≤row.2.1 ∧ row.2.1≤522585 ∧ row.2.2≤20) ∧
    (24,522585,20)∈visits := by decide +kernel

/-- All eligible visits in the initial window recover within twenty rounds.
    The visit at offset 24 attains this bound. -/
theorem recovery_envelope :
    (∀ i, i<44 → Eligible (width i) → ∃ d, d≤20 ∧ LeastReturn i d) ∧
    width 24=522585 ∧ LeastReturn 24 20 := by
  obtain ⟨_,_,_,bounds,longest⟩ := statistics
  obtain ⟨_,_,w24,r24⟩ := row_spec longest
  refine ⟨?_,w24,r24⟩
  intro i hi elig
  obtain ⟨⟨k,w,d⟩,row,eq⟩ := List.mem_map.mp ((early_iff hi).mp elig)
  change k=i at eq
  subst k
  exact ⟨d,(bounds _ row).2.2,(row_spec row).2.2.2⟩

#print axioms recovery_envelope
#print axioms early_iff
#print axioms row_spec
#print axioms exact_table
#print axioms statistics

end Antihydra.WidthRecoveryVisits
