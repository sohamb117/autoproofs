import proofs.LogRank.SignedCovarianceBlocks
import Mathlib.Data.Nat.Sqrt

/-! Almost all pairs agreeing off at most one coordinate force a large
set of rows agreeing off a single common coordinate. All error bounds
are counts of ordered pairs or rows. -/

namespace LogRank.VarianceBlockApprox

open Finset

variable {I X Z : Type*} [Fintype I] [Fintype X]

/-- The pair differs in at least two coordinates. -/
def Bad (H : I→X→Z) (x y : X) : Prop :=
  ∃ i j,i≠j ∧ H i x≠H i y ∧ H j x≠H j y

noncomputable def neighbors (H : I→X→Z) (x : X) : Finset X := by
  classical
  exact univ.filter (fun y ↦ Bad H y x)

/-- Number of ordered bad pairs among the N² ordered pairs of rows. -/
noncomputable def badPairs (H : I→X→Z) : ℕ := ∑ x,(neighbors H x).card

omit [Fintype I] in
theorem mem_neighbors (H : I→X→Z) (x y : X) : y∈neighbors H x ↔ Bad H y x := by
  classical
  simp [neighbors]

/-- Rows differing from the anchor in exactly one block. -/
noncomputable def changing (H : I→X→Z) (a : X) : Finset X := by
  classical
  exact univ.filter (fun x ↦ ¬Bad H x a ∧ ∃ j,H j x≠H j a)

theorem mem_changing (H : I→X→Z) (a x : X) :
    x∈changing H a ↔ ¬Bad H x a ∧ ∃ j,H j x≠H j a := by
  classical
  simp [changing]

/-- Removing the anchor's bad neighbors and v single-block changes
outside its largest fiber leaves one varying coordinate. Each discarded
fiber is charged against all rows changing a single coordinate. -/
theorem fiber_witness [Nonempty I] [Nonempty X] (H : I→X→Z) :
    ∃ (a : X) (i : I) (E : Finset X) (v : ℕ),
      (neighbors H a).card ≤ badPairs H/Fintype.card X ∧
      E.card ≤ (neighbors H a).card+v ∧ v≤(changing H a).card ∧
      (changing H a).card*v≤badPairs H ∧
      ∀ x∉E,∀ j,j≠i → H j x=H j a := by
  classical
  let B := badPairs H
  obtain ⟨a,_,minimal⟩ := (Finset.univ : Finset X).exists_min_image (fun x ↦ (neighbors H x).card)
    Finset.univ_nonempty
  have anchor : (neighbors H a).card≤B/Fintype.card X := by
    apply (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
    calc
      _ = ∑ _x : X,(neighbors H a).card := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum minimal
  let moves (x : X) := ∃ j,H j x≠H j a
  let G := (Finset.univ : Finset X).filter (fun x ↦ ¬Bad H x a ∧ moves x)
  let tag (x : X) := if h : moves x then h.choose else Classical.choice ‹Nonempty I›
  let fiber (i : I) := G.filter (fun x ↦ tag x=i)
  have moved (x : X) (hx : x∈G) : H (tag x) x≠H (tag x) a := by
    have exists' := (Finset.mem_filter.mp hx).2.2
    simpa only [tag,dif_pos exists'] using exists'.choose_spec
  have off (x : X) (hx : x∈G) (j : I) (diff : j≠tag x) : H j x=H j a := by
    by_contra distinct
    exact (Finset.mem_filter.mp hx).2.1 ⟨j,tag x,diff,distinct,moved x hx⟩
  have separated (x : X) (hx : x∈G) (y : X) (hy : y∈G) (diff : tag x≠tag y) : Bad H y x := by
    refine ⟨tag x,tag y,diff,?_,?_⟩
    · rw [off y hy _ diff]
      exact Ne.symm (moved x hx)
    · rw [off x hx _ (Ne.symm diff)]
      exact moved y hy
  obtain ⟨i,_,largest⟩ := (Finset.univ : Finset I).exists_max_image (fun j ↦ (fiber j).card)
    Finset.univ_nonempty
  let extra := G \ fiber i
  have size (j : I) : (G \ fiber j).card+(fiber j).card=G.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  have lower (x : X) (hx : x∈G) : extra.card≤(neighbors H x).card := by
    have h := largest (tag x) (Finset.mem_univ _)
    have maxSize := size i
    have mySize := size (tag x)
    change extra.card+(fiber i).card=G.card at maxSize
    apply (show extra.card≤(G \ fiber (tag x)).card by omega).trans
    apply Finset.card_le_card
    intro y hy
    obtain ⟨inG,out⟩ := Finset.mem_sdiff.mp hy
    apply (mem_neighbors ..).mpr
    exact separated x hx y inG (fun eq ↦ out (Finset.mem_filter.mpr ⟨inG,eq.symm⟩))
  have charge : G.card*extra.card≤B := by
    calc
      _ = ∑ _x∈G,extra.card := by simp
      _ ≤ ∑ x∈G,(neighbors H x).card := Finset.sum_le_sum lower
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  refine ⟨a,i,neighbors H a ∪ extra,extra.card,anchor,Finset.card_union_le ..,
    Finset.card_le_card Finset.sdiff_subset,charge,?_⟩
  intro x kept j other
  by_cases changes : moves x
  · have good : x∈G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun bad ↦
      kept (Finset.mem_union_left _ ((mem_neighbors ..).mpr bad)),changes⟩
    have member : x∈fiber i := by
      by_contra excluded
      exact kept (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨good,excluded⟩))
    have tagEq := (Finset.mem_filter.mp member).2
    exact off x good j (tagEq ▸ other)
  · exact by_contra (fun ne ↦ changes ⟨j,ne⟩)

/-- There is an anchor and one coordinate outside which every
nonexceptional row agrees with the anchor. The B/N term counts the
anchor's bad neighbors; sqrt(B) bounds the other discarded rows. -/
theorem approximate [Nonempty I] [Nonempty X] (H : I→X→Z) :
    ∃ (a : X) (i : I) (E : Finset X),
      E.card ≤ badPairs H/Fintype.card X+Nat.sqrt (badPairs H) ∧
      ∀ x∉E,∀ j,j≠i → H j x=H j a := by
  obtain ⟨a,i,E,v,anchor,size,le,charge,ok⟩ := fiber_witness H
  have small := Nat.le_sqrt.mpr ((Nat.mul_le_mul_right v le).trans charge)
  exact ⟨a,i,E,size.trans (Nat.add_le_add anchor small),ok⟩

variable {Y : Type*} {T : I→Type*} [∀ i,Fintype (T i)]

open UniversalCompletion XorCoverProtocol ResidueProtocol

/-- Bob names one block and Alice sends its pattern. The resulting
public output is always Boolean and its errors in column y are bounded
by B_y / N + floor(sqrt B_y). -/
theorem protocol [Nonempty X] [Nonempty I] (M : Matrix X Y ℤ) (pat : ∀ i,X→T i)
    (H : ∀ i,T i→Y→ℤ) (offset : Y→ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (decomp : ∀ x y,M x y=offset y+∑ i,H i (pat i x) y)
    (a d : ℕ) (blocks : Fintype.card I≤2^a) (patterns : ∀ i,Fintype.card (T i)≤2^d) :
    ∃ p : Protocol X Y,p.cost≤a+d+1 ∧ (∀ x y,p.eval x y=0 ∨ p.eval x y=1) ∧
      ∀ y,let B := badPairs (fun i x ↦ H i (pat i x) y);
        (Finset.univ.filter (fun x ↦ p.eval x y≠M x y)).card≤B/Fintype.card X+Nat.sqrt B := by
  classical
  choose anchor tag E size agrees using fun y ↦ approximate (fun i x ↦ H i (pat i x) y)
  let value (i : I) (t : T i) (y : Y) := M (anchor y) y+H i t y-H i (pat i (anchor y)) y
  let out (i : I) (t : T i) : Protocol X Y := .bob (fun y ↦ decide (value i t y=1)) (.leaf 1) (.leaf 0)
  have second (i : I) := announce d 1 (patterns i) (pat i) (out i) (fun _ ↦ le_rfl)
  choose q costQ evalQ using second
  obtain ⟨p,cost,eval⟩ := announce a (d+1) blocks tag (fun i ↦ swap (q i))
    (fun i ↦ by simpa only [swap_cost] using costQ i)
  have output (x : X) (y : Y) :
      (swap p).eval x y=if value (tag y) (pat (tag y) x) y=1 then 1 else 0 := by
    rw [swap_eval,eval,swap_eval,evalQ]
    simp [out,Protocol.eval]
  refine ⟨swap p,by rw [swap_cost]; omega,fun x y ↦ by rw [output]; split <;> simp,?_⟩
  intro y
  apply (Finset.card_le_card (t:=E y) _).trans (size y)
  intro x wrong
  have error := (Finset.mem_filter.mp wrong).2
  by_contra kept
  have diff : M x y-M (anchor y) y=∑ j,(H j (pat j x) y-H j (pat j (anchor y)) y) := by
    rw [decomp,decomp,Finset.sum_sub_distrib]; ring
  rw [Finset.sum_eq_single (tag y)] at diff
  · have correct : value (tag y) (pat (tag y) x) y=M x y := by dsimp [value]; omega
    apply error
    rw [output,correct]
    rcases binary x y with bit|bit <;> simp [bit]
  · intro j _ other
    rw [agrees y x kept j other,sub_self]
  · simp

end LogRank.VarianceBlockApprox
