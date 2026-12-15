import proofs.LogRank.RankWidthProtocol

/-! Complete subset-versus-coordinate incidence has an easy index protocol
but requires linear crossing rank in every decomposition tree. -/

namespace LogRank.RankWidthIncidence

open Matrix RankWidthTree RankWidthDrop UniversalCompletion XorCoverProtocol

variable (Y : Type*) [Fintype Y] [DecidableEq Y]

def incidence : Matrix (Y → Bool) Y ℤ := fun x y ↦ if x y then 1 else 0

theorem rank_eq (K : Type*) [Field K] : ((incidence Y).map (Int.castRingHom K)).rank = Fintype.card Y := by
  classical
  let singleton (i j : Y) : Bool := decide (i=j)
  have eye : (((incidence Y).map (Int.castRingHom K)).submatrix singleton id) = (1 : Matrix Y Y K) := by
    ext i j
    by_cases h : i=j <;> simp [incidence,singleton,Matrix.submatrix,Matrix.one_apply,h]
  have le := IntegerRankReduction.submatrix_le ((incidence Y).map (Int.castRingHom K)) singleton id
  rw [eye,Matrix.rank_one] at le
  exact Nat.le_antisymm (Matrix.rank_le_card_width _) le

omit [DecidableEq Y] in
theorem protocol (d : ℕ) (size : Fintype.card Y ≤ 2^d) :
    ∃ p : Protocol (Y → Bool) Y, p.cost ≤ d+1 ∧ ∀ x y, p.eval x y = incidence Y x y := by
  let next (j : Y) : Protocol Y (Y → Bool) := .bob (fun x ↦ x j) (.leaf 1) (.leaf 0)
  obtain ⟨q,hq,ev⟩ := announce d 1 size id next (fun _ ↦ le_rfl)
  exact ⟨ResidueProtocol.swap q,by simpa only [ResidueProtocol.swap_cost] using hq,
    fun x y ↦ (ResidueProtocol.swap_eval _ _ _).trans ((ev y x).trans (by cases h : x y <;> simp [next,Protocol.eval,incidence,h]))⟩

/-- A surviving word is determined by its values on the omitted coordinates
and by at most rank-many entries on the retained coordinates. -/
theorem row_cap (K : Type*) [Field K] (A : Finset (Y → Bool)) (B : Finset Y) :
    A.card ≤ 2^(blockRank ((incidence Y).map (Int.castRingHom K)) A B + (Finset.univ \ B).card) := by
  classical
  let N : Matrix B A Bool := fun j x ↦ x.val j.val
  let H := N.map (ProfileProtocol.bitValue K)
  obtain ⟨basis,decode,ev⟩ := ProfileProtocol.one_way_bits N K
  let G := Finset.univ \ B
  let msg (x : A) (i : Fin H.rank) := x.val (basis i).val
  let send (x : A) : (Fin H.rank → Bool) × (G → Bool) := (msg x,fun j ↦ x.val j.val)
  have inj : Function.Injective send := by
    intro x v he
    apply Subtype.ext
    funext j
    by_cases hj : j∈B
    · let b : B := ⟨j,hj⟩
      have fst : msg x = msg v := congrArg Prod.fst he
      exact (ev b x).symm.trans ((congrArg (decode b) fst).trans (ev b v))
    · let g : G := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact congrFun (congrArg Prod.snd he) g
  have bound := Fintype.card_le_of_injective send inj
  have rep : H = (RankCutProtocol.sectionMatrix ((incidence Y).map (Int.castRingHom K)) A B).transpose := by
    ext j x
    cases h : x.val j.val <;> simp [H,N,incidence,ProfileProtocol.bitValue,Matrix.transpose_apply,Matrix.submatrix,h]
  have rank : H.rank = blockRank ((incidence Y).map (Int.castRingHom K)) A B := by rw [rep,Matrix.rank_transpose]
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,rank,pow_add,G] using bound

theorem opposite_le (K : Type*) [Field K] (A : Finset (Y → Bool)) (B : Finset Y) (w : ℕ)
    (big : 2^Fintype.card Y ≤ 3*A.card)
    (low : blockRank ((incidence Y).map (Int.castRingHom K)) A B ≤ w) : B.card ≤ w+1 := by
  classical
  have cap := (row_cap Y K A B).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right low _))
  have total : B.card+(Finset.univ \ B).card = Fintype.card Y := by
    rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
  by_contra! h
  let t := w+(Finset.univ \ B).card
  have lim : 2^(t+2) ≤ 2^Fintype.card Y := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  have positive : 0 < 2^t := Nat.two_pow_pos _
  have eqn : 2^(t+2) = 4*2^t := by rw [pow_add,Nat.mul_comm]; norm_num
  change A.card ≤ 2^t at cap
  rw [eqn] at lim
  omega

theorem linear_width (K : Type*) [Field K] (T : RankWidthTree.Tree ((Y → Bool) ⊕ Y))
    (cover : ∀ x, Sum.inl x ∈ T.leaves) (w : ℕ) (width : Width ((incidence Y).map (Int.castRingHom K)) T w) :
    Fintype.card Y ≤ 2*w+2 := by
  classical
  by_cases nzero : Fintype.card Y=0
  · omega
  let B := (Finset.univ : Finset (Y → Bool))
  let f : (Y → Bool) ↪ (Y → Bool) ⊕ Y := Function.Embedding.inl
  have cov : B.map f ⊆ T.leaves := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
    exact cover x
  have bc : B.card = 2^Fintype.card Y := by simp [B]
  have many : 2 ≤ B.card := bc.symm ▸ (Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ Fintype.card Y by omega))
  obtain ⟨s,edge,left,right⟩ := balanced_edge_map T f B cov many
  have dim := width s edge
  have rcount : (B.filter (fun x ↦ f x ∈ s)).card = (rowSide s).card := rfl
  rw [rcount,bc] at left right
  have complement : (Finset.univ \ rowSide s).card + (rowSide s).card = 2^Fintype.card Y := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    exact bc
  have d1 := opposite_le Y K _ _ w left dim.1
  have d2 := opposite_le Y K _ _ w (by omega) dim.2
  have total : (Finset.univ \ colSide s).card+(colSide s).card = Fintype.card Y :=
    (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).trans Finset.card_univ
  omega

end LogRank.RankWidthIncidence
