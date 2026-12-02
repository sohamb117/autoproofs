import proofs.Antihydra.WidthRecoveryFloor
import proofs.Antihydra.WidthRecoveryVisits

namespace Antihydra.WidthRecoveryTest

open WidthRecoveryVisits

/-- Exact visit widths and first positive return delays over the closed
    interval from round 1048576 to round 1572864, including offset zero. -/
theorem all_visits {i d : ℕ} {w : ℤ} (hi : i≤524288) :
    (i,w,d)∈visits ↔ Eligible (width i) ∧ width i=w ∧ LeastReturn i d := by
  by_cases early : i<44
  · exact exact_table early
  have tooHigh := WidthRecoveryFloor.postvisit_minimum.2 i (by omega) hi
  change 522586≤width i at tooHigh
  constructor
  · intro row
    have cutoff := (row_spec row).1
    omega
  · rintro ⟨eligible,_,_⟩
    exact False.elim ((by omega : ¬width i≤522585) eligible.2)

/-- Every observed eligible visit recovered within 20 rounds, with its
    first positive recovery inside the tested interval. -/
theorem all_recovered {i : ℕ} (hi : i≤524288) (eligible : Eligible (width i)) :
    ∃ d, LeastReturn i d ∧ d≤20 ∧ i+d≤44 := by
  have early : i<44 := by
    by_contra! late
    have min := WidthRecoveryFloor.postvisit_minimum.2 i late hi
    change 522586≤width i at min
    have cap := eligible.2
    omega
  obtain ⟨⟨s,w,d⟩,row,offset⟩ := List.mem_map.mp ((early_iff early).mp eligible)
  change s=i at offset
  subst s
  obtain ⟨_,finish,_,first⟩ := row_spec row
  exact ⟨d,first,(statistics.2.2.2.1 _ row).2.2,finish⟩

/-- The upper bound is attained at the top eligible width. -/
theorem worst_visit : width 24=522585 ∧ LeastReturn 24 20 :=
  (row_spec statistics.2.2.2.2).2.2

#print axioms all_visits
#print axioms all_recovered
#print axioms worst_visit

end Antihydra.WidthRecoveryTest
