import proofs.LogRank.ResidueProtocol
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Real.Basic

/-! A deterministic protocol for matrices whose distinct rows, under coordinatewise
addition modulo two, lie in few cosets of a common subgroup. -/

namespace LogRank.XorCoverProtocol

open Matrix LogRank.UniversalCompletion LogRank.ModThreeIntersection
noncomputable section

abbrev Bit := ZMod 2
abbrev Row (Y : Type*) := Y → Bit

def phase (b : Bit) : ℝ := if b = 0 then 1 else -1

theorem phase_add (a b : Bit) : phase (a+b) = phase a * phase b := by
  fin_cases a <;> fin_cases b <;> norm_num [phase]
  decide

private theorem phase_ne (a : Bit) : phase a ≠ 0 := by
  unfold phase
  split <;> norm_num

private theorem phase_injective : Function.Injective phase := by
  intro a b h
  fin_cases a <;> fin_cases b <;> norm_num [phase] at *

def signs {Y : Type*} (a : Row Y) : Y → ℝ := fun y ↦ phase (a y)

def character {Y : Type*} (H : AddSubgroup (Row Y)) (y : Y) :
    Multiplicative H →* ℝ where
  toFun h := phase (h.toAdd.val y)
  map_one' := by simp [phase]
  map_mul' a b := phase_add _ _

noncomputable def spectrum {Y : Type*} [Fintype Y] (H : AddSubgroup (Row Y)) :
    Finset (Multiplicative H →* ℝ) := by
  classical
  exact Finset.univ.image (character H)

private theorem spectrum_bound {Y : Type*} [Fintype Y] (H : AddSubgroup (Row Y))
    [Fintype H] (D : Matrix H Y ℝ) (hD : ∀ h, D.row h = signs h.val) :
    (spectrum H).card ≤ D.rank := by
  classical
  let B := spectrum H
  have reps (b : B) : ∃ y, character H y = b.val := by
    have hb := b.property
    change b.val ∈ Finset.univ.image (character H) at hb
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hb
    exact ⟨y,he⟩
  choose rep hr using reps
  let f : B → H → ℝ := fun b ↦ D.col (rep b)
  have li : LinearIndependent ℝ f := by
    have hi := (linearIndependent_monoidHom (Multiplicative H) ℝ).comp
      (fun b : B ↦ b.val) Subtype.val_injective
    convert hi using 1
    funext b h
    change D h (rep b) = b.val (Multiplicative.ofAdd h)
    rw [← hr b]
    exact congrFun (hD h) (rep b)
  have inc : Submodule.span ℝ (Set.range f) ≤ Submodule.span ℝ (Set.range D.col) := by
    apply Submodule.span_mono
    rintro _ ⟨b,rfl⟩
    exact ⟨rep b,rfl⟩
  rw [D.rank_eq_finrank_span_cols]
  simpa [finrank_span_eq_card li, B] using Submodule.finrank_mono inc

private def scale {Y : Type*} (v : Row Y) : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) where
  toFun f := fun y ↦ phase (v y) * f y
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]

private theorem scale_injective {Y : Type*} (v : Row Y) : Function.Injective (scale v) := by
  intro a b hab
  funext y
  exact mul_left_cancel₀ (phase_ne _) (congrFun hab y)

private theorem basis_rows {Y : Type*} [Fintype Y] (H : AddSubgroup (Row Y)) [Fintype H]
    (D : Matrix H Y ℝ) :
    ∃ u : Fin D.rank → H, LinearIndependent ℝ (fun i ↦ D.row (u i)) := by
  rw [D.rank_eq_finrank_span_row]
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range D.row)
  choose u hu using hf
  exact ⟨u, by simpa only [hu] using hi⟩

/-- Translate an independent family of Walsh rows and count its intersections
with the input rows in each coset. The rank factor may be any real subspace
containing all signed input rows. -/
theorem cover_spectrum {Y : Type*} [Fintype Y] (A C : Finset (Row Y))
    (H : AddSubgroup (Row Y)) [Fintype H]
    (hc : ∀ a : A, ∃ c : C, a.val - c.val ∈ H)
    (W : Submodule ℝ (Y → ℝ)) (hw : ∀ a : A, signs a.val ∈ W) :
    A.card * (spectrum H).card ≤ C.card * Fintype.card H * Module.finrank ℝ W := by
  classical
  let D : Matrix H Y ℝ := fun h ↦ signs h.val
  obtain ⟨u,hi⟩ := basis_rows H D
  choose center hcenter using hc
  let delta (a : A) : H := ⟨a.val - (center a).val, hcenter a⟩
  let locate (p : A × Fin D.rank) : C × H := (center p.1, delta p.1 - u p.2)
  let S (q : C × H) := Finset.univ.filter (fun p ↦ locate p = q)
  have fibre (q : C × H) : (S q).card ≤ Module.finrank ℝ W := by
    have eqn (p : S q) :
        p.val.1.val = q.1.val + q.2.val + (u p.val.2).val := by
      have hp : locate p.val = q := (Finset.mem_filter.mp p.property).2
      rw [← congrArg (fun q : C × H ↦ q.1.val) hp, ← congrArg (fun q : C × H ↦ q.2.val) hp]
      change p.val.1.val = (center p.val.1).val +
        ((p.val.1.val - (center p.val.1).val) - (u p.val.2).val) + (u p.val.2).val
      abel
    let idx (p : S q) := p.val.2
    have idx_inj : Function.Injective idx := by
      intro a b hab
      apply Subtype.ext
      apply Prod.ext _ hab
      apply Subtype.ext
      rw [eqn a, eqn b, show a.val.2 = b.val.2 from hab]
    have part := hi.comp idx idx_inj
    let v := q.1.val + q.2.val
    have lind : LinearIndependent ℝ (fun p : S q ↦ signs p.val.1.val) := by
      convert part.map' (scale v) (LinearMap.ker_eq_bot.mpr (scale_injective v)) using 1
      funext p y
      rw [eqn p]
      exact phase_add _ _
    have inc : Submodule.span ℝ (Set.range (fun p : S q ↦ signs p.val.1.val)) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      exact hw p.val.1
    simpa [finrank_span_eq_card lind] using Submodule.finrank_mono inc
  have count := Finset.card_le_mul_card_image_of_maps_to
    (f := locate) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (Module.finrank ℝ W) (fun q _ ↦ fibre q)
  have cc : A.card * D.rank ≤ C.card * Fintype.card H * Module.finrank ℝ W := by
    simpa [Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using count
  exact (Nat.mul_le_mul_left _ (spectrum_bound H D (fun _ ↦ rfl))).trans cc

private def announceWord {X Y : Type*} : (n : ℕ) → (X → Word n) →
    (Word n → Protocol X Y) → Protocol X Y
  | 0, _, next => next ()
  | n+1, msg, next => .alice (fun x ↦ (msg x).1)
      (announceWord n (fun x ↦ (msg x).2) (fun w ↦ next (true,w)))
      (announceWord n (fun x ↦ (msg x).2) (fun w ↦ next (false,w)))

private theorem announce_eval {X Y : Type*} (n : ℕ) (msg : X → Word n)
    (next : Word n → Protocol X Y) (x : X) (y : Y) :
    (announceWord n msg next).eval x y = (next (msg x)).eval x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    generalize h : msg x = v
    rcases v with ⟨b,w⟩
    cases b <;> simp [announceWord, Protocol.eval, h, ih]

private theorem announce_cost {X Y : Type*} (n : ℕ) (msg : X → Word n)
    (next : Word n → Protocol X Y) (b : ℕ) (hb : ∀ w, (next w).cost ≤ b) :
    (announceWord n msg next).cost ≤ n+b := by
  induction n with
  | zero => simpa only [announceWord, Nat.zero_add] using hb ()
  | succ n ih =>
    have u := ih (fun x ↦ (msg x).2) (fun w ↦ next (true,w)) (fun w ↦ hb (true,w))
    have v := ih (fun x ↦ (msg x).2) (fun w ↦ next (false,w)) (fun w ↦ hb (false,w))
    simp only [announceWord, Protocol.cost]
    omega

/-- Alice sends a finite message to choose a continuation protocol. -/
theorem announce {X Y I : Type*} [Fintype I] (m b : ℕ)
    (hi : Fintype.card I ≤ 2^m) (msg : X → I) (next : I → Protocol X Y)
    (hb : ∀ i, (next i).cost ≤ b) :
    ∃ p : Protocol X Y, p.cost ≤ m+b ∧ ∀ x y, p.eval x y = (next (msg x)).eval x y := by
  classical
  let enc : I ↪ Word m := ((Fintype.equivFin I).toEmbedding.trans
    (Fin.castLEEmb (by simpa [card_word] using hi : Fintype.card I ≤ Fintype.card (Word m)))).trans
      (Fintype.equivFin (Word m)).symm.toEmbedding
  let cont (w : Word m) : Protocol X Y := if h : ∃ i, enc i = w then next h.choose else .leaf 0
  have ce (i : I) : cont (enc i) = next i := by
    have he : ∃ j, enc j = enc i := ⟨i,rfl⟩
    simp [cont, he, enc.injective he.choose_spec]
  refine ⟨announceWord m (enc ∘ msg) cont, announce_cost m _ _ b ?_, ?_⟩
  · intro w
    unfold cont
    split
    · exact hb _
    · simp [Protocol.cost]
  · intro x y
    simp only [announce_eval, Function.comp_apply, ce]

def rowBits {X Y : Type*} (M : Matrix X Y ℤ) (x : X) : Row Y := fun y ↦ (M x y : Bit)

noncomputable def rows {X Y : Type*} [Fintype X] (M : Matrix X Y ℤ) : Finset (Row Y) := by
  classical
  exact Finset.univ.image (rowBits M)

theorem mem_rows {X Y : Type*} [Fintype X] (M : Matrix X Y ℤ) (a : Row Y) :
    a ∈ rows M ↔ ∃ x, rowBits M x = a := by
  classical
  simp only [rows, Finset.mem_image, Finset.mem_univ, true_and]

/-- The signed rows and the all-ones row lie in a common real space of dimension at most rank + 1. -/
theorem signed_row_space {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) :
    ∃ W : Submodule ℝ (Y → ℝ), (1 : Y → ℝ) ∈ W ∧ (∀ a : rows M, signs a.val ∈ W) ∧
      Module.finrank ℝ W ≤ (M.map (Int.castRingHom ℝ)).rank+1 := by
  classical
  let D := M.map (Int.castRingHom ℝ)
  let U := Submodule.span ℝ (Set.range D.row)
  let v : Y → ℝ := fun _ ↦ 1
  let V := Submodule.span ℝ ({v} : Set (Y → ℝ))
  refine ⟨U ⊔ V, ?_, ?_, ?_⟩
  · apply (show V ≤ U ⊔ V from le_sup_right)
    exact Submodule.subset_span (Set.mem_singleton v)
  · intro a
    obtain ⟨x,hx⟩ := (mem_rows M a.val).mp a.property
    have eqn : signs a.val = (-2:ℝ) • D.row x + v := by
      funext y
      rcases hM x y with h|h <;> norm_num [← hx, signs, rowBits, phase, D, Matrix.map_apply,
        Matrix.row_apply, v, h]
    rw [eqn]
    apply Submodule.add_mem_sup
    · exact U.smul_mem _ (Submodule.subset_span ⟨x,rfl⟩)
    · exact Submodule.subset_span (Set.mem_singleton v)
  · have hV : Module.finrank ℝ V ≤ 1 := by
      by_cases h : v = 0
      · change Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Y → ℝ))) ≤ 1
        rw [h, Submodule.span_zero_singleton, finrank_bot]
        decide
      · exact (finrank_span_singleton h).le
    rw [D.rank_eq_finrank_span_row]
    exact (Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add_left hV _)

private theorem send_coset {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (C : Finset (Row Y)) (H : AddSubgroup (Row Y))
    [Fintype H] (hc : ∀ a : rows M, ∃ c : C, a.val - c.val ∈ H)
    (m n : ℕ) (hm : C.card ≤ 2^m)
    (hn : 2 * (spectrum H).card ≤ 2^n) :
    ∃ p : Protocol X Y, p.cost ≤ m+n+1 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  let A := rows M
  let B := spectrum H
  have hsend : Fintype.card (B × Bit) ≤ 2^n := by
    simpa [B, Fintype.card_prod, ZMod.card, Nat.mul_comm] using hn
  let a (x : X) : A := ⟨rowBits M x, (mem_rows M _).mpr ⟨x,rfl⟩⟩
  choose center hcenter using hc
  let delta (x : X) : H := ⟨(a x).val - (center (a x)).val, hcenter _⟩
  let b (y : Y) : B := ⟨character H y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  let tell (v : B × Bit) : Protocol X Y := .alice
    (fun x ↦ decide (phase v.2 * v.1.val (Multiplicative.ofAdd (delta x)) = -1)) (.leaf 1) (.leaf 0)
  have ht (c : C) : ∃ p : Protocol X Y, p.cost ≤ n+1 ∧
      ∀ x y, p.eval x y = (tell (b y, c.val y)).eval x y := by
    obtain ⟨p,hp,he⟩ := announce n 1 hsend (fun y ↦ (b y, c.val y))
      (fun v ↦ ResidueProtocol.swap (tell v)) (fun v ↦ by rw [ResidueProtocol.swap_cost]; rfl)
    exact ⟨ResidueProtocol.swap p, by simpa [ResidueProtocol.swap_cost] using hp,
      fun x y ↦ by rw [ResidueProtocol.swap_eval, he, ResidueProtocol.swap_eval]⟩
  choose sub hsub esub using ht
  obtain ⟨p,hp,he⟩ := announce m (n+1) (by simpa using hm) (fun x ↦ center (a x)) sub hsub
  refine ⟨p, by omega, ?_⟩
  intro x y
  rw [he, esub]
  have ph : phase ((center (a x)).val y) *
      (b y).val (Multiplicative.ofAdd (delta x)) = phase (rowBits M x y) := by
    change phase _ * phase ((a x).val y - (center (a x)).val y) = _
    rw [← phase_add, add_sub_cancel]
  simp only [tell, Protocol.eval, ph, decide_eq_true_eq]
  rcases hM x y with h|h <;> norm_num [rowBits, phase, h]

/-- Alice identifies the coset containing her row. Bob identifies the character
of his column on the subgroup and sends its value on the coset representative.
Alice then announces the output bit. Repeated input rows and columns are allowed. -/
theorem coset_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (C : Finset (Row Y)) (H : AddSubgroup (Row Y))
    [Fintype H] (hc : ∀ a : rows M, ∃ c : C, a.val - c.val ∈ H)
    (hH : Fintype.card H ≤ (rows M).card) (m n : ℕ) (hm : C.card ≤ 2^m)
    (hn : 2 * (C.card * ((M.map (Int.castRingHom ℝ)).rank+1)) ≤ 2^n) :
    ∃ p : Protocol X Y, p.cost ≤ m+n+1 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  let A := rows M
  let B := spectrum H
  obtain ⟨W,_,hw,hd⟩ := signed_row_space M hM
  have hh := cover_spectrum A C H hc W hw
  have hpos : 0 < A.card := (Fintype.card_pos (α := H)).trans_le hH
  have hb : B.card ≤ C.card * ((M.map (Int.castRingHom ℝ)).rank+1) := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc A.card * B.card ≤ C.card * Fintype.card H * Module.finrank ℝ W := hh
         _ ≤ C.card * A.card * ((M.map (Int.castRingHom ℝ)).rank+1) :=
           Nat.mul_le_mul (Nat.mul_le_mul_left _ hH) hd
         _ = _ := by ac_rfl
  exact send_coset M hM C H hc m n hm ((Nat.mul_le_mul_left 2 hb).trans hn)

/-- The transcript count uses both the number of cosets and their average
density. The subgroup may be larger than the input row set. -/
theorem cover_protocol_with_space {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (E C : Finset (Row Y)) (inc : rows M ⊆ E)
    (H : AddSubgroup (Row Y))
    [Fintype H] (hc : ∀ a : E, ∃ c : C, a.val - c.val ∈ H)
    (W : Submodule ℝ (Y → ℝ)) (hw : ∀ a : E, signs a.val ∈ W) (d : ℕ)
    (budget : C.card^2 * Fintype.card H * Module.finrank ℝ W
      ≤ E.card * 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ d+4 ∧ ∀ x y, p.eval x y = M x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨.leaf 0, Nat.zero_le _, fun x ↦ isEmptyElim x⟩
  | inr ex =>
    cases isEmpty_or_nonempty Y with
    | inl _ => exact ⟨.leaf 0, Nat.zero_le _, fun _ y ↦ isEmptyElim y⟩
    | inr ey =>
      let A := E
      let B := spectrum H
      let a : A := ⟨rowBits M (Classical.choice ex), inc ((mem_rows M _).mpr ⟨_,rfl⟩)⟩
      obtain ⟨c,_⟩ := hc a
      have pa := Finset.card_pos.mpr (show A.Nonempty from ⟨a.val,a.property⟩)
      have pc := Finset.card_pos.mpr (show C.Nonempty from ⟨c.val,c.property⟩)
      have pb : 0 < B.card := Finset.card_pos.mpr
        ⟨character H (Classical.choice ey), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have count := cover_spectrum A C H hc W hw
      have cb : C.card * B.card ≤ 2^d := by
        apply Nat.le_of_mul_le_mul_left _ pa
        calc A.card * (C.card * B.card) = C.card * (A.card * B.card) := by ac_rfl
             _ ≤ C.card * (C.card * Fintype.card H * Module.finrank ℝ W) :=
                 Nat.mul_le_mul_left _ count
             _ = C.card^2 * Fintype.card H * Module.finrank ℝ W := by ring
             _ ≤ _ := budget
      have bits : C.card.log2 + B.card.log2 ≤ d := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        rw [pow_add]
        exact (Nat.mul_le_mul (Nat.log2_self_le pc.ne') (Nat.log2_self_le pb.ne')).trans cb
      have bitsB : 2*B.card ≤ 2^(B.card.log2+2) := by
        simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left 2 (Nat.lt_log2_self.le : B.card ≤ 2^(B.card.log2+1))
      obtain ⟨p,hp,ep⟩ := send_coset M hM C H (fun a ↦ hc ⟨a.val, inc a.property⟩) _ _ Nat.lt_log2_self.le bitsB
      exact ⟨p, by omega, ep⟩

/-- Specialization to the real rank of the original Boolean matrix. -/
theorem weighted_coset_protocol {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (C : Finset (Row Y)) (H : AddSubgroup (Row Y))
    [Fintype H] (hc : ∀ a : rows M, ∃ c : C, a.val - c.val ∈ H) (d : ℕ)
    (budget : C.card^2 * Fintype.card H * ((M.map (Int.castRingHom ℝ)).rank+1)
      ≤ (rows M).card * 2^d) :
    ∃ p : Protocol X Y, p.cost ≤ d+4 ∧ ∀ x y, p.eval x y = M x y := by
  obtain ⟨W,_,hw,hd⟩ := signed_row_space M hM
  exact cover_protocol_with_space M hM (rows M) C (fun _ ha ↦ ha) H hc W hw d
    ((Nat.mul_le_mul_left _ hd).trans budget)

end
end LogRank.XorCoverProtocol
