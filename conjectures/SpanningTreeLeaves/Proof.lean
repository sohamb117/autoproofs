import conjectures.SpanningTreeLeaves.Sharpness

namespace Autoproofs.Leaves

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

theorem conjecture_157 (G : SimpleGraph V) (hc : G.Connected) (L m : ℕ)
    (hL : MaximumValue (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)
      (fun T => (leaves T).card) L)
    (hm : MaximumValue (Center G) (fun c => (layer G c (ecc G c)).edgeFinset.card) m) :
    ((leaves G).card : ℝ) + Real.sqrt (2 * (m : ℝ)) ≤ L := by
  obtain ⟨c, _, hm'⟩ := hm.1
  obtain ⟨T, hTG, ht, hb⟩ := root_bound G hc c (ecc G c)
    (fun v => Finset.le_sup (f := fun v => G.dist v c) (mem_univ v))
  rw [← hm']
  exact hb.trans (by exact_mod_cast hL.2 T ⟨hTG, ht⟩)

end
end Autoproofs.Leaves
