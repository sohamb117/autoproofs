import proofs.LogRank.UniversalCompletion

/-! The adjacency matrix of a complete graph on n+1 vertices loses one
dimension exactly in fields in which n vanishes. -/

namespace LogRank.FieldRankGadgets

open Matrix
variable {K : Type*} [Field K]

def clique (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of (fun _ _ ↦ (1 : K)) - 1

theorem clique_action (n : ℕ) (x : Fin (n+1) → K) :
    (clique K n).mulVecLin x = fun i ↦ (∑ j, x j) - x i := by
  change (clique K n) *ᵥ x = _
  rw [clique, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct]

theorem clique_rank (n : ℕ) [DecidableEq K] :
    (clique K n).rank = if (n : K) = 0 then n else n+1 := by
  classical
  let u : Fin (n+1) → K := fun _ ↦ 1
  have hu : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have ker (x : Fin (n+1) → K) :
      x ∈ LinearMap.ker (clique K n).mulVecLin ↔ ∀ i, (∑ j, x j) = x i := by
    rw [LinearMap.mem_ker, clique_action, funext_iff]
    simp only [Pi.zero_apply, sub_eq_zero]
  have nul := (clique K n).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_fin] at nul
  by_cases h : (n : K) = 0
  · rw [if_pos h]
    have k : LinearMap.ker (clique K n).mulVecLin = Submodule.span K {u} := by
      ext x
      rw [ker, Submodule.mem_span_singleton]
      constructor
      · intro hx
        exact ⟨∑ j, x j, funext fun i ↦ by simpa [u] using hx i⟩
      · rintro ⟨c, rfl⟩ i
        simp [u, Nat.cast_add, h]
    rw [k, finrank_span_singleton hu] at nul
    omega
  · rw [if_neg h]
    have k : LinearMap.ker (clique K n).mulVecLin = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      have e := (ker x).mp hx
      let total := ∑ j, x j
      have c : ∀ i, x i = total := fun i ↦ (e i).symm
      have t : total = (n+1 : K) * total := by
        calc total = ∑ i : Fin (n+1), total := Finset.sum_congr rfl (fun i _ ↦ c i)
             _ = _ := by simp
      have tz : total = 0 := (mul_eq_zero.mp (show (n:K)*total=0 by linear_combination -t)).resolve_left h
      change x = 0
      ext i
      exact (c i).trans tz
    rw [k, finrank_bot, add_zero] at nul
    exact nul


theorem rank_block_sum {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    (A : Matrix X Y K) (B : Matrix U V K) : (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let T := fromBlocks A 0 0 B
  have act (v : Y ⊕ V → K) :
      T.mulVecLin v = Sum.elim (A.mulVecLin (v ∘ Sum.inl)) (B.mulVecLin (v ∘ Sum.inr)) := by
    simp [T, Matrix.mulVecLin_apply, fromBlocks_mulVec]
  have hx (v : LinearMap.range T.mulVecLin) :
      v.val ∘ Sum.inl ∈ LinearMap.range A.mulVecLin := by
    obtain ⟨t, ht⟩ := v.property
    refine ⟨t ∘ Sum.inl, ?_⟩
    rw [← ht, act]
    rfl
  have hy (v : LinearMap.range T.mulVecLin) :
      v.val ∘ Sum.inr ∈ LinearMap.range B.mulVecLin := by
    obtain ⟨t, ht⟩ := v.property
    refine ⟨t ∘ Sum.inr, ?_⟩
    rw [← ht, act]
    rfl
  let split : LinearMap.range T.mulVecLin →ₗ[K]
      LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin :=
    { toFun := fun v ↦ (⟨v.val ∘ Sum.inl, hx v⟩, ⟨v.val ∘ Sum.inr, hy v⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective split := by
    intro v w h
    apply Subtype.ext
    funext z
    cases z with
    | inl x => exact congrFun (congrArg (fun z ↦ z.1.val) h) x
    | inr y => exact congrFun (congrArg (fun z ↦ z.2.val) h) y
  have surj : Function.Surjective split := by
    rintro ⟨⟨a, va, ha⟩, ⟨b, vb, hb⟩⟩
    let c := Sum.elim a b
    have hc : c ∈ LinearMap.range T.mulVecLin := by
      refine ⟨Sum.elim va vb, ?_⟩
      rw [act]
      change Sum.elim (A.mulVecLin va) (B.mulVecLin vb) = _
      rw [ha, hb]
    exact ⟨⟨c, hc⟩, rfl⟩
  have e := (LinearEquiv.ofBijective split ⟨inj, surj⟩).finrank_eq
  simpa [Matrix.rank, Module.finrank_prod] using e


universe u
/-- Each list entry n adds n+1 vertices. Repetitions give independent copies. -/
def Padded (X : Type u) : List ℕ → Type u
  | [] => X
  | n :: tail => Fin (n+1) ⊕ Padded X tail

instance paddedFintype {X : Type u} [Fintype X] (tags : List ℕ) : Fintype (Padded X tags) := by
  induction tags with
  | nil => exact inferInstanceAs (Fintype X)
  | cons n tail ih => exact inferInstanceAs (Fintype (Fin (n+1) ⊕ Padded X tail))

def originalIndex (X : Type u) : (tags : List ℕ) → X → Padded X tags
  | [], x => x
  | _ :: tail, x => Sum.inr (originalIndex X tail x)

def pad {X Y R : Type*} [Ring R] (M : Matrix X Y R) :
    (tags : List ℕ) → Matrix (Padded X tags) (Padded Y tags) R
  | [] => M
  | n :: tail => fromBlocks (clique R n) 0 0 (pad M tail)

theorem original_submatrix {X Y R : Type*} [Ring R] (M : Matrix X Y R) (tags : List ℕ) :
    (pad M tags).submatrix (originalIndex X tags) (originalIndex Y tags) = M := by
  induction tags with
  | nil => rfl
  | cons n tail ih => exact ih

theorem binary_pad {X Y : Type*} (M : Matrix X Y ℤ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1)
    (tags : List ℕ) : ∀ i j, pad M tags i j = 0 ∨ pad M tags i j = 1 := by
  induction tags with
  | nil => exact hM
  | cons n tail ih =>
    rintro (i|i) (j|j) <;> simp [pad, clique, Matrix.one_apply, ih]
    by_cases h : i = j <;> simp [h]

theorem cast_pad {X Y : Type*} (M : Matrix X Y ℤ) (tags : List ℕ) :
    (pad M tags).map (Int.castRingHom K) = pad (M.map (Int.castRingHom K)) tags := by
  induction tags with
  | nil => rfl
  | cons n tail ih =>
    ext (i|i) (j|j) <;> simp [pad, clique, Matrix.one_apply, Matrix.map_apply]
    exact congrFun (congrFun ih i) j

/-- Total contribution of the extra blocks to rank over K. -/
def extraRank (K : Type*) [Field K] [DecidableEq K] (tags : List ℕ) : ℕ :=
  (tags.map (fun (n : ℕ) ↦ if (n : K) = 0 then n else n+1)).sum

theorem rank_pad {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq K]
    (M : Matrix X Y K) (tags : List ℕ) : (pad M tags).rank = M.rank + extraRank K tags := by
  induction tags with
  | nil => simp [pad, extraRank]
  | cons n tail ih =>
    change (fromBlocks (clique K n) 0 0 (pad M tail)).rank = _
    rw [rank_block_sum, clique_rank, ih]
    simp [extraRank, Nat.add_comm, Nat.add_left_comm]

/-- One fixed Boolean integer matrix realizes the stated rank over every field. -/
theorem rank_pad_every_field {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (tags : List ℕ) (F : Type*) [Field F] [DecidableEq F] :
    ((pad M tags).map (Int.castRingHom F)).rank =
      (M.map (Int.castRingHom F)).rank + extraRank F tags := by rw [cast_pad, rank_pad]


def extraDimension (tags : List ℕ) : ℕ := (tags.map (· + 1)).sum

theorem extraRank_zero_char [CharZero K] [DecidableEq K] (tags : List ℕ)
    (ht : ∀ n ∈ tags, Nat.Prime n) : extraRank K tags = extraDimension tags := by
  induction tags with
  | nil => rfl
  | cons n tail ih =>
    have hn := ht n (List.mem_cons_self)
    have htail : ∀ m ∈ tail, Nat.Prime m := fun m hm ↦ ht m (List.mem_cons_of_mem _ hm)
    have hcast : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne_zero
    simp only [extraRank, extraDimension, List.map_cons, List.sum_cons, if_neg hcast]
    exact congrArg (n + 1 + ·) (ih htail)

theorem extraRank_prime_char (p : ℕ) (hp : Nat.Prime p) [CharP K p] [DecidableEq K]
    (tags : List ℕ) (ht : ∀ n ∈ tags, Nat.Prime n) :
    extraRank K tags + tags.count p = extraDimension tags := by
  induction tags with
  | nil => rfl
  | cons n tail ih =>
    have hn := ht n (List.mem_cons_self)
    have htail : ∀ m ∈ tail, Nat.Prime m := fun m hm ↦ ht m (List.mem_cons_of_mem _ hm)
    have e := ih htail
    have hpcast : (n : K) = 0 ↔ p = n :=
      (CharP.cast_eq_zero_iff K p n).trans (Nat.prime_dvd_prime_iff_eq hp hn)
    by_cases heq : n = p
    · subst n
      change ((if (p:K)=0 then p else p+1) + extraRank K tail) +
        (p::tail).count p = (p+1) + extraDimension tail
      rw [if_pos (hpcast.mpr rfl), List.count_cons_self]
      omega
    · change ((if (n:K)=0 then n else n+1) + extraRank K tail) +
        (n::tail).count p = (n+1) + extraDimension tail
      rw [if_neg (fun h ↦ heq (hpcast.mp h).symm), List.count_cons_of_ne heq]
      omega

universe w
open LogRank.FieldIndependent LogRank.UniversalCompletion

/-- For a prime list with repetitions, a single Boolean completion has exactly
as much rank loss in characteristic p as the multiplicity of p in the list. -/
theorem prescribed_drops {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (K : Type*) [Field K] [CharZero K] (M : Matrix X Y ℤ) (hM : Binary M)
    (tags : List ℕ) (ht : ∀ n ∈ tags, Nat.Prime n) :
    let r := (M.map (Int.castRingHom K)).rank
    ∃ s : Finset Y, ∃ N : Matrix (Padded ((s ⊕ s) ⊕ X) tags) (Padded ((s ⊕ s) ⊕ Y) tags) ℤ,
      Binary N ∧ (∃ f g, N.submatrix f g = M) ∧
      2 * s.card ≤ 4 * r * ((r + 7).log2 + 1) ∧
      (∀ (F : Type w) [Field F] [CharZero F],
        (N.map (Int.castRingHom F)).rank = 2 * s.card + extraDimension tags) ∧
      (∀ (F : Type w) [Field F] (p : ℕ), Nat.Prime p → ∀ [CharP F p],
        (N.map (Int.castRingHom F)).rank + tags.count p = 2 * s.card + extraDimension tags) := by
  classical
  obtain ⟨s, A, hA, hsub, _, _, hsize, hfields⟩ := universal_completion K M hM
  refine ⟨s, pad A tags, binary_pad A hA tags, ?_, hsize, ?_, ?_⟩
  · refine ⟨originalIndex _ tags ∘ Sum.inr, originalIndex _ tags ∘ Sum.inr, ?_⟩
    exact (congrArg (fun B ↦ B.submatrix Sum.inr Sum.inr) (original_submatrix A tags)).trans hsub
  · intro F _ _
    rw [rank_pad_every_field, hfields F, extraRank_zero_char tags ht]
  · intro F _ p hp _
    rw [rank_pad_every_field, hfields F, Nat.add_assoc, extraRank_prime_char p hp tags ht]

end LogRank.FieldRankGadgets
