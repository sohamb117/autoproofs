import proofs.LogRank.BooleanMomentSpace
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic

/-! The square-free monomials retained by degree-ordered Gaussian elimination
form a downset. Their counts by degree give the filtered evaluation ranks. -/

namespace LogRank.StandardMonomialBasis

open Finset Submodule BooleanMomentSpace

noncomputable section

section Greedy

variable {A V : Type*} [Fintype A] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

def before (v : A → V) (key : A → ℕ) (n : ℕ) : Submodule ℝ V :=
  span ℝ {z | ∃ a, key a < n ∧ z = v a}

def kept (v : A → V) (key : A → ℕ) : Finset A := by
  classical
  exact univ.filter fun a ↦ v a ∉ before v key (key a)

private theorem count_before (v : A → V) (key : A → ℕ) (inj : Function.Injective key) (n : ℕ) :
    ((kept v key).filter fun a ↦ key a < n).card = Module.finrank ℝ (before v key n) := by
  classical
  induction n with
  | zero =>
    have empty : before v key 0 = ⊥ := by simp [before]
    rw [empty,finrank_bot]
    simp
  | succ n ih =>
    by_cases existsKey : ∃ a, key a = n
    · obtain ⟨a,ha⟩ := existsKey
      have next : before v key (n+1) = before v key n ⊔ span ℝ {v a} := by
        rw [before,before,←span_union]
        congr 1
        ext z
        constructor
        · rintro ⟨b,hb,rfl⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h|h
          · exact Or.inl ⟨b,h,rfl⟩
          · exact Or.inr (by rw [inj (h.trans ha.symm)]; rfl)
        · rintro (⟨b,hb,rfl⟩|rfl)
          · exact ⟨b,by omega,rfl⟩
          · exact ⟨a,by omega,rfl⟩
      rw [next]
      by_cases dep : v a ∈ before v key n
      · have hsub := (span_singleton_le_iff_mem (v a) (before v key n)).mpr dep
        rw [sup_eq_left.mpr hsub,←ih]
        congr 1
        ext b
        by_cases h:b=a
        · subst b
          simp [kept,ha,dep]
        · have diff : key b ≠ n := fun e ↦ h (inj (e.trans ha.symm))
          have iff' : key b<n+1 ↔ key b<n := by omega
          simp only [mem_filter,iff']
      · have dis := disjoint_span_singleton.mpr (fun h ↦ (dep h).elim)
        have nz : v a ≠ 0 := fun eqn ↦ dep (eqn ▸ (before v key n).zero_mem)
        have dim := Submodule.finrank_sup_add_finrank_inf_eq (before v key n) (span ℝ {v a})
        rw [dis.eq_bot,finrank_bot,Nat.add_zero,finrank_span_singleton nz] at dim
        rw [dim,←ih]
        have insert_eq : (kept v key).filter (fun b ↦ key b < n+1) =
            insert a ((kept v key).filter fun b ↦ key b < n) := by
          ext b
          by_cases h:b=a
          · subst b
            simp [kept,ha,dep]
          · have diff : key b ≠ n := fun e ↦ h (inj (e.trans ha.symm))
            have iff' : key b<n+1 ↔ key b<n := by omega
            simp only [mem_filter,mem_insert, h,false_or,iff']
        rw [insert_eq,card_insert_of_not_mem (by simp [ha])]
    · have none (a : A) : key a ≠ n := fun h ↦ existsKey ⟨a,h⟩
      have lt' (a:A) : key a<n+1 ↔ key a<n := by have := none a; omega
      have equal : before v key (n+1) = before v key n := by
        apply congrArg (span ℝ)
        ext z
        constructor <;> rintro ⟨a,ha,rfl⟩
        · exact ⟨a,(lt' a).mp ha,rfl⟩
        · exact ⟨a,(lt' a).mpr ha,rfl⟩
      rw [equal,←ih]
      congr 1
      ext a
      simp only [mem_filter,lt']

end Greedy

section Monomial

variable {I Y : Type*} [Fintype I]

private def label (I : Type*) [Fintype I] : I ↪ ℕ :=
  (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding

private def mask (s : Finset I) : ℕ := ∑ i ∈ s, 2^(label I i)
private def radix (I : Type*) [Fintype I] := mask (univ : Finset I)+1
private def key (s : Finset I) := radix I*s.card+mask s

private theorem mask_lt (s : Finset I) : mask s < radix I := by
  apply Nat.lt_succ_of_le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ ↦ Nat.zero_le _)

private theorem radix_pos : 0 < radix I := Nat.succ_pos _

private theorem degree_key (s : Finset I) : key s / radix I = s.card := by
  rw [key,Nat.mul_add_div radix_pos,Nat.div_eq_of_lt (mask_lt s),Nat.add_zero]

private theorem injective_key : Function.Injective (key : Finset I → ℕ) := by
  intro s t h
  have deg := congrArg (· / radix I) h
  simp only [degree_key] at deg
  have same : mask s = mask t := by simpa only [key,deg,Nat.add_right_inj] using h
  apply Finset.map_injective (label I)
  apply Finset.geomSum_injective (by decide : 2 ≤ 2)
  simpa only [Finset.sum_map,mask] using same

private theorem key_insert [DecidableEq I] (i : I) (s : Finset I) (missing : i ∉ s) :
    key (insert i s) = key s + (radix I+2^(label I i)) := by
  simp only [key,card_insert_of_not_mem missing,mask,sum_insert missing,Nat.mul_add,Nat.mul_one]
  omega

private theorem insert_earlier [DecidableEq I] (i : I) (s t : Finset I)
    (missing : i ∉ s) (early : key t < key s) : key (insert i t) < key (insert i s) := by
  rw [key_insert i s missing]
  by_cases inT : i∈t
  · rw [insert_eq_of_mem inT]
    exact early.trans_le (Nat.le_add_right ..)
  · rw [key_insert i t inT]
    omega

def family (p : Y → Finset I) : Finset (Finset I) := by
  classical
  exact kept (mono p) key

private theorem remove_one [DecidableEq I] (p : Y → Finset I) (s : Finset I) (i : I)
    (missing : i ∉ s) (keep : insert i s ∈ family p) : s ∈ family p := by
  classical
  simp only [family,kept,mem_filter,mem_univ,true_and] at keep ⊢
  intro dep
  apply keep
  let L : (Y→ℝ) →ₗ[ℝ] (Y→ℝ) :=
    { toFun := fun v ↦ mono p {i} * v
      map_add' := fun _ _ ↦ mul_add ..
      map_smul' := fun a v ↦ by ext y; change _*(a*_) = a*(_*_); ring }
  have prod (t : Finset I) : L (mono p t) = mono p (insert i t) := by
    change mono p {i} * mono p t = _
    rw [←BooleanMomentSpace.union]
    congr 1
  have incl : before (mono p) key (key s) ≤ (before (mono p) key (key (insert i s))).comap L := by
    apply span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change L (mono p t) ∈ before (mono p) key (key (insert i s))
    rw [prod]
    exact subset_span ⟨insert i t,insert_earlier i s t missing ht,rfl⟩
  rw [←prod]
  exact incl dep

theorem down_closed (p : Y → Finset I) {s t : Finset I} (sub : s ⊆ t)
    (selected : t ∈ family p) : s ∈ family p := by
  classical
  revert sub selected
  refine Finset.strongInductionOn (p:=fun u ↦ s⊆u → u∈family p → s∈family p) t ?_
  intro t ih sub selected
  by_cases eqn : s=t
  · exact eqn ▸ selected
  obtain ⟨i,hi,hs⟩ := exists_of_ssubset (ssubset_of_subset_of_ne sub eqn)
  apply ih (t.erase i) (erase_ssubset hi) (subset_erase.mpr ⟨sub,hs⟩)
  apply remove_one p _ i (not_mem_erase _ _)
  simpa only [insert_erase hi] using selected

/-- The number of chosen square-free monomials up to every degree is
the dimension of the corresponding evaluation space. -/
theorem degree_count [Fintype Y] (p : Y → Finset I) (k : ℕ) :
    ((family p).filter fun s ↦ s.card ≤ k).card = Module.finrank ℝ (degreeSpace p k) := by
  classical
  let n := (k+1)*radix I
  have cutoff (s : Finset I) : key s < n ↔ s.card ≤ k := by
    change key s < (k+1)*radix I ↔ _
    rw [←Nat.div_lt_iff_lt_mul radix_pos,degree_key]
    omega
  have space : before (mono p) key n = degreeSpace p k := by
    apply congrArg (span ℝ)
    ext z
    constructor <;> rintro ⟨s,hs,rfl⟩
    · exact ⟨s,(cutoff s).mp hs,rfl⟩
    · exact ⟨s,(cutoff s).mpr hs,rfl⟩
  have h := count_before (mono p) key injective_key n
  rw [space] at h
  simpa only [family,cutoff] using h

/-- The retained monomials up to degree k span all evaluations up to that degree. -/
theorem degree_span (p : Y → Finset I) (k : ℕ) :
    span ℝ (Set.range (fun z : (family p).filter (fun s ↦ s.card ≤ k) ↦ mono p z.val)) =
      degreeSpace p k := by
  classical
  let F := (family p).filter (fun s ↦ s.card ≤ k)
  let U := span ℝ (Set.range (fun z : F ↦ mono p z.val))
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact BooleanMomentSpace.mem _ _ _ (mem_filter.mp z.property).2
  · have generate (m : ℕ) : ∀ s : Finset I, key s = m → s.card ≤ k → mono p s ∈ U := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro s hm low
        by_cases retained : s ∈ family p
        · exact subset_span ⟨(⟨s,mem_filter.mpr ⟨retained,low⟩⟩ : F),rfl⟩
        · have dep : mono p s ∈ before (mono p) key (key s) := by
            simpa only [family,kept,mem_filter,mem_univ,true_and,not_not] using retained
          apply (show before (mono p) key (key s) ≤ U from ?_) dep
          apply span_le.mpr
          rintro _ ⟨t,ht,rfl⟩
          have degree : t.card ≤ s.card := by
            rw [←degree_key t,←degree_key s]
            exact Nat.div_le_div_right ht.le
          exact ih (key t) (ht.trans_eq hm) t rfl (degree.trans low)
    apply span_le.mpr
    rintro _ ⟨s,low,rfl⟩
    exact generate _ s rfl low

/-- Gaussian elimination also gives linear independence of the retained evaluations. -/
theorem degree_independent [Fintype Y] (p : Y → Finset I) (k : ℕ) :
    LinearIndependent ℝ (fun z : (family p).filter (fun s ↦ s.card ≤ k) ↦ mono p z.val) := by
  classical
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card _ = Module.finrank ℝ (span ℝ (Set.range (fun z : (family p).filter (fun s ↦ s.card ≤ k) ↦ mono p z.val)))
  rw [degree_span,Fintype.card_coe,degree_count]

/-- The degree-(k+1) layer has size equal to the increment of the
dimension between the two consecutive degrees. -/
theorem layer_count [Fintype Y] (p : Y → Finset I) (k : ℕ) :
    ((family p).filter fun s ↦ s.card = k+1).card =
      Module.finrank ℝ (degreeSpace p (k+1)) - Module.finrank ℝ (degreeSpace p k) := by
  classical
  let upper := (family p).filter fun s ↦ s.card ≤ k+1
  have parts := Finset.filter_card_add_filter_neg_card_eq_card (s:=upper) (fun s ↦ s.card ≤ k)
  have old : upper.filter (fun s ↦ s.card ≤ k) = (family p).filter (fun s ↦ s.card ≤ k) := by
    ext s
    simp only [upper,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans (Nat.le_succ _)⟩,h.2⟩⟩
  have fresh : upper.filter (fun s ↦ ¬s.card ≤ k) = (family p).filter (fun s ↦ s.card=k+1) := by
    ext s
    simp only [upper,mem_filter]
    constructor
    · rintro ⟨⟨sel,lo⟩,hi⟩
      exact ⟨sel,by omega⟩
    · rintro ⟨sel,e⟩
      exact ⟨⟨sel,e.le⟩,by omega⟩
  rw [old,fresh,degree_count] at parts
  have dim : upper.card = Module.finrank ℝ (degreeSpace p (k+1)) := degree_count p (k+1)
  omega

private theorem times_coordinate (p : Y → Finset I) (i : I) (z : Y → ℝ)
    (hz : z ∈ degreeSpace p (Fintype.card I)) :
    mono p {i} * z ∈ degreeSpace p (Fintype.card I) := by
  classical
  apply Submodule.span_induction (p:=fun v _ ↦ mono p {i} * v ∈ degreeSpace p (Fintype.card I)) _ _ _ _ hz
  · rintro _ ⟨s,_,rfl⟩
    rw [←BooleanMomentSpace.union]
    exact BooleanMomentSpace.mem _ _ _ (card_le_univ _)
  · simp
  · intro _ _ _ _ h h'
    rw [mul_add]
    exact (degreeSpace p _).add_mem h h'
  · intro c v _ h
    rw [mul_smul_comm]
    exact (degreeSpace p _).smul_mem c h

private theorem indicator_mem [DecidableEq I] (p : Y → Finset I) (s : Finset I) :
    (fun y ↦ if p y=s then (1:ℝ) else 0) ∈ degreeSpace p (Fintype.card I) := by
  classical
  let U := degreeSpace p (Fintype.card I)
  let test (t : Finset I) (y : Y) : ℝ := if ∀ i∈t, (i∈p y ↔ i∈s) then 1 else 0
  have allTest (t : Finset I) : test t ∈ U := by
    induction t using Finset.induction_on with
    | empty =>
      have id : test ∅ = mono p ∅ := by ext y; simp [test,BooleanMomentSpace.mono]
      rw [id]
      exact BooleanMomentSpace.mem _ _ _ (card_le_univ _)
    | @insert i t _ ih =>
      have close := times_coordinate p i (test t) ih
      by_cases hs:i∈s
      · have id : test (insert i t) = mono p {i} * test t := by
          ext y
          by_cases hy:i∈p y <;> by_cases rest:∀ j∈t, (j∈p y ↔ j∈s) <;>
            simp [test,BooleanMomentSpace.mono,hs,hy,rest]
        exact id ▸ close
      · have id : test (insert i t) = test t - mono p {i} * test t := by
          ext y
          by_cases hy:i∈p y <;> by_cases rest:∀ j∈t, (j∈p y ↔ j∈s) <;>
            simp [test,BooleanMomentSpace.mono,hs,hy,rest]
        exact id ▸ U.sub_mem ih close
  have finalTest : (fun y ↦ if p y=s then (1:ℝ) else 0) = test univ := by
    ext y
    by_cases e:p y=s
    · simp [test,e]
    · have ne : ¬ ∀ i, i∈p y ↔ i∈s := fun h ↦ e (Finset.ext h)
      simp [test,e,ne]
  rw [finalTest]
  exact allTest univ

/-- Full-degree Boolean functions have one free value per realized
coordinate profile, including when different inputs share a profile. -/
theorem full_degree [Fintype Y] [DecidableEq I] (p : Y → Finset I) :
    Module.finrank ℝ (degreeSpace p (Fintype.card I)) = (univ.image p).card := by
  classical
  let P := univ.image p
  let q (y : Y) : P := ⟨p y,mem_image_of_mem p (mem_univ y)⟩
  let pull := LinearMap.funLeft ℝ ℝ q
  have onto : Function.Surjective q := by
    intro z
    obtain ⟨y,_,e⟩ := mem_image.mp z.property
    exact ⟨y,Subtype.ext e⟩
  have inject : Function.Injective pull := by
    intro u v h
    funext z
    obtain ⟨y,rfl⟩ := onto z
    exact congrFun h y
  have exactSpace : degreeSpace p (Fintype.card I) = LinearMap.range pull := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨s,_,rfl⟩
      exact ⟨mono (fun z : P ↦ z.val) s,rfl⟩
    · rintro _ ⟨u,rfl⟩
      let point (z : P) (y : Y) : ℝ := if p y=z.val then 1 else 0
      have repr : pull u = ∑ z : P, u z • point z := by
        ext y
        change u (q y) = _
        rw [Finset.sum_apply]
        symm
        calc
          _ = (u (q y) • point (q y)) y := by
            apply Finset.sum_eq_single (q y)
            · intro z _ diff
              have ne : p y ≠ z.val := fun h ↦ diff (Subtype.ext h.symm)
              simp [point,ne]
            · simp
          _ = _ := by simp [point,q]
      rw [repr]
      apply Submodule.sum_mem
      intro z _
      exact (degreeSpace p _).smul_mem _ (indicator_mem p z.val)
  rw [exactSpace,LinearMap.finrank_range_of_inj inject,Module.finrank_pi]
  exact Fintype.card_coe P

theorem card_family [Fintype Y] [DecidableEq I] (p : Y → Finset I) :
    (family p).card = (univ.image p).card := by
  classical
  have dim := degree_count p (Fintype.card I)
  have all : (family p).filter (fun s ↦ s.card ≤ Fintype.card I) = family p :=
    filter_eq_self.mpr (fun s _ ↦ card_le_univ s)
  rw [all,full_degree] at dim
  exact dim

end Monomial

end
end LogRank.StandardMonomialBasis
