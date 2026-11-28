import conjectures.EccentricityDomination.Atlas.N2
import conjectures.EccentricityDomination.Atlas.N3
import conjectures.EccentricityDomination.Atlas.N4
import conjectures.EccentricityDomination.Atlas.N5
import conjectures.EccentricityDomination.Atlas.N6

namespace Autoproofs.Eccentricity
open Autoproofs.SmallGraphs

/-- The hypothesis cross-multiplies the average eccentricity and maximum transmission.
Every finite simple graph can be relabeled by Fin n. -/
theorem conjecture_321 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hn : 1 < Fintype.card V) (hh : Hyp G) : Parity.WellTotal G := by
  have size := order_bound G hc hn hh
  have small {n : Nat} (hn : 1 < n) (hu : n ≤ 6) (H : SimpleGraph (Fin n)) : Claim H := by
    have casesN : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl
    · exact Atlas.N2.allGraphs H
    · exact Atlas.N3.allGraphs H
    · exact Atlas.N4.allGraphs H
    · exact Atlas.N5.allGraphs H
    · exact Atlas.N6.allGraphs H
  exact claimIso (SimpleGraph.Iso.map (Fintype.equivFin V) G) (small hn size _) hc hh

end Autoproofs.Eccentricity
