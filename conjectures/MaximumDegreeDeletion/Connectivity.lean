import conjectures.MaximumDegreeDeletion.Construction
import Mathlib.Combinatorics.SimpleGraph.Path

namespace Autoproofs.Fano

/-- The Boolean incidence construction, as a mathlib simple graph. -/
def graph : SimpleGraph V where
  Adj x y := adj x y = true
  symm x y h := (simple.2 x y).symm.trans h
  loopless x h := Bool.noConfusion ((simple.1 x).symm.trans h)

theorem graph_connected : graph.Connected := by
  have path (x : V) : graph.Reachable x 0 := by
    rcases connected x with hx | h | ⟨y,hxy,hy⟩ | ⟨y,z,hxy,hyz,hz⟩
    · subst x; exact SimpleGraph.Reachable.refl _
    · exact (show graph.Adj x 0 from h).reachable
    · exact (show graph.Adj x y from hxy).reachable.trans (show graph.Adj y 0 from hy).reachable
    · exact (show graph.Adj x y from hxy).reachable.trans
        ((show graph.Adj y z from hyz).reachable.trans (show graph.Adj z 0 from hz).reachable)
  exact ⟨fun x y => (path x).trans (path y).symm⟩

/-- Both numerical contradictions, together with connectivity of the very same graph. -/
theorem connectedWitness :
    graph.Connected ∧ IsIndepDomNumber 3 ∧ IsAlphaOutside maximum 2 ∧ IsAlphaOutside large 2 ∧
    ¬ (3 ≤ 2 + 2 * inducedEdgeCount maximum / 3) ∧
    ¬ (3 ≤ 2 + 2 * inducedMaximumDegree large / 3) := by
  refine ⟨graph_connected, independentDominationNumber, counterexampleData.2.1,
    counterexampleData.2.2.1, ?_, ?_⟩ <;> decide +kernel

end Autoproofs.Fano
