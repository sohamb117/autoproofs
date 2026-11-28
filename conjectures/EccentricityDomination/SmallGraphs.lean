import conjectures.DoubleForkTree.Distance
import conjectures.EvenDistanceDomination.Proof
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Autoproofs.SmallGraphs
open Finset SimpleGraph
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W]

noncomputable def ecc (G : SimpleGraph V) (c : V) := univ.sup (fun v => G.dist c v)
noncomputable def total (G : SimpleGraph V) (c : V) := ∑ v, G.dist c v
/-- Cross-multiplied form of average eccentricity ≥ maximum transmission / 3. -/
def Hyp (G : SimpleGraph V) := ∀ v, Fintype.card V * total G v ≤ 3 * ∑ w, ecc G w
def Claim (G : SimpleGraph V) := G.Connected → Hyp G → Parity.WellTotal G

theorem order_bound (G : SimpleGraph V) (hc : G.Connected) (hn : 1 < Fintype.card V) (hh : Hyp G) :
    Fintype.card V ≤ 6 := by
  classical
  letI := hc.nonempty
  obtain ⟨a,_,hma⟩ := (univ : Finset V).exists_max_image (ecc G) univ_nonempty
  obtain ⟨b,_,hmb⟩ := (univ : Finset V).exists_max_image (G.dist a) univ_nonempty
  have he : ecc G a = G.dist a b := le_antisymm (Finset.sup_le hmb) (le_sup (mem_univ b))
  let d := G.dist a b
  have ec (v : V) : ecc G v ≤ d := (hma v (mem_univ _)).trans_eq he
  have av : ∑ v, ecc G v ≤ Fintype.card V * d := by
    simpa using (sum_le_sum (s := (univ : Finset V)) (fun v _ => ec v))
  have trans (v : V) : total G v ≤ 3*d := by
    have h := (hh v).trans (Nat.mul_le_mul_left 3 av)
    have hh' : Fintype.card V * total G v ≤ Fintype.card V * (3*d) := by simpa [Nat.mul_left_comm] using h
    exact Nat.le_of_mul_le_mul_left hh' (by omega)
  have tri (v : V) : d ≤ G.dist a v + G.dist b v := by
    rw [dist_comm (u := b) (v := v)]
    exact hc.dist_triangle
  have sm := sum_le_sum (s := (univ : Finset V)) (fun v _ => tri v)
  rw [sum_add_distrib] at sm
  have sm' : Fintype.card V * d ≤ total G a + total G b := by simpa [total] using sm
  obtain ⟨z,hz⟩ := Fintype.exists_ne_of_one_lt_card hn a
  have dp := (hc a z).pos_dist_of_ne (Ne.symm hz)
  have le := hmb z (mem_univ _)
  have dpos : 0 < d := by dsimp [d]; omega
  have bound : Fintype.card V * d ≤ 6*d := by have := trans a; have := trans b; omega
  exact Nat.le_of_mul_le_mul_right bound dpos

/-- Transport of the graph-theoretic claim along a relabeling. -/
theorem claimIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hH : Claim H) : Claim G := by
  classical
  intro hc hh
  have hHC : H.Connected := by
    letI := hc.nonempty.map e
    exact ⟨fun x y => by simpa using ((hc (e.symm x) (e.symm y)).map e.toHom)⟩
  have dis (x y : V) : H.dist (e x) (e y) = G.dist x y := by
    apply le_antisymm
    · obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
      exact (H.dist_le (p.map e.toHom)).trans_eq (by simpa using hp)
    · obtain ⟨p,hp⟩ := hHC.exists_walk_length_eq_dist (e x) (e y)
      have hl := G.dist_le (p.map e.symm.toHom)
      simpa [hp] using hl
  have eqecc (x : V) : ecc H (e x) = ecc G x := by
    apply le_antisymm <;> apply Finset.sup_le
    · intro y _
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [dis]
      exact le_sup (mem_univ z)
    · intro y _
      rw [← dis]
      exact le_sup (mem_univ (e y))
  have eqtotal (x : V) : total H (e x) = total G x := by
    unfold total
    rw [← Equiv.sum_comp e.toEquiv (H.dist (e x))]
    change (∑ y, H.dist (e x) (e y)) = ∑ y, G.dist x y
    simp only [dis]
  have hypH : Hyp H := by
    intro w
    obtain ⟨x,rfl⟩ := e.surjective w
    rw [eqtotal,← Fintype.card_congr e.toEquiv,← Equiv.sum_comp e.toEquiv (ecc H)]
    change Fintype.card V * total G x ≤ 3 * ∑ y, ecc H (e y)
    simpa only [eqecc] using hh x
  have respect (D : Finset V) : Parity.Total G D ↔ Parity.Total H (D.map e.toEquiv.toEmbedding) := by
    constructor
    · intro hd w
      obtain ⟨v,rfl⟩ := e.surjective w
      obtain ⟨x,hx,ha⟩ := hd v
      exact ⟨e x,mem_map.mpr ⟨_,hx,rfl⟩,e.map_adj_iff.mpr ha⟩
    · intro hd v
      obtain ⟨w, hw, ha⟩ := hd (e v)
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
      exact ⟨x,hx,e.map_adj_iff.mp ha⟩
  intro D hm E hE
  have hmH : Parity.MinimalTotal H (D.map e.toEquiv.toEmbedding) := by
    refine ⟨(respect D).mp hm.1,?_⟩
    intro K hK ht
    let J := K.map e.symm.toEquiv.toEmbedding
    have eq : J.map e.toEquiv.toEmbedding = K := by
      ext w
      change w ∈ (K.map e.toEquiv.symm.toEmbedding).map e.toEquiv.toEmbedding ↔ w ∈ K
      simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
    have htJ : Parity.Total G J := (respect J).mpr (eq ▸ ht)
    have subJ : J ⊆ D := by
      intro x hx
      have hm' : e x ∈ J.map e.toEquiv.toEmbedding := mem_map.mpr ⟨_,hx,rfl⟩
      rw [eq] at hm'
      obtain ⟨z,hz,he⟩ := mem_map.mp (hK hm')
      exact e.injective he ▸ hz
    rw [← eq]
    exact Finset.map_subset_map.mpr (hm.2 _ subJ htJ)
  simpa using hH hHC hypH _ hmH _ ((respect E).mp hE)

/-- Index the strict lower triangle of an adjacency matrix, one bit per unordered pair. -/
def ix {n : Nat} (x y : Fin n) : Nat :=
  let hi := max x.val y.val
  hi * (hi-1) / 2 + min x.val y.val

def graph (n b : Nat) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ b.testBit (ix x y) = true
  symm x y h := ⟨h.1.symm,by simpa [ix,max_comm,min_comm] using h.2⟩
  loopless _ h := h.1 rfl
instance {n b} : DecidableRel (graph n b).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ b.testBit (ix x y) = true))

/-- Every labeled graph has a bounded integer code once the index range and uniqueness are checked. -/
theorem represent {n k} (G : SimpleGraph (Fin n))
    (bound : ∀ x y : Fin n, x ≠ y → ix x y < k)
    (unique : ∀ x y u v : Fin n, x ≠ y → u ≠ v → ix x y = ix u v →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ∃ b : Fin (2^k), G = graph n b := by
  classical
  let bit (j : Fin k) := decide (∃ x y : Fin n, G.Adj x y ∧ ix x y = j.val)
  let bs := List.ofFn bit
  let code := BitVec.ofBoolListLE bs
  have len : bs.length = k := by simp [bs]
  have small : code.toNat < 2^k := len ▸ code.isLt
  refine ⟨⟨code.toNat,small⟩,?_⟩
  ext x y
  change G.Adj x y ↔ x ≠ y ∧ code.toNat.testBit (ix x y) = true
  by_cases h : x = y
  · subst y; simp
  · have ht := bound x y h
    have hb : code.toNat.testBit (ix x y) = bit ⟨ix x y,ht⟩ := by
      change code.getLsbD (ix x y) = _
      rw [BitVec.getLsb_ofBoolListLE]
      simp [bs,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,ht]
    rw [hb]; simp only [bit,decide_eq_true_eq,h,true_and]
    constructor
    · intro ha; exact ⟨h,x,y,ha,rfl⟩
    · rintro ⟨_,u,v,ha,he⟩
      rcases unique u v x y ha.ne h he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ha
      · exact ha.symm

end Autoproofs.SmallGraphs
