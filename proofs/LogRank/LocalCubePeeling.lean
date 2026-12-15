import proofs.LogRank.LocalCubeProtocol
import proofs.LogRank.HardCorePeeling

/-! Remove every row and column with a sparse representation simultaneously.
Only a strict rank drop on the remaining central submatrix is charged. -/

namespace LogRank.LocalCubePeeling

open Matrix Finset UniversalCompletion RankCutProtocol SparseBooleanDictionary

noncomputable section

variable {X Y : Type*}

/-- A real linear description of all columns using d publicly specified bits. -/
structure Dictionary (N : Matrix X Y ℤ) (d : ℕ) where
  bits : X → Fin d → Bool
  coeff : Y → Fin d → ℝ
  represents : ∀ x y, (N x y : ℝ) = CubeSliceCount.value (coeff y) (bits x)

/-- Actual basis columns provide such a description at the ordinary real rank. -/
theorem exists_dictionary [Fintype X] [Fintype Y] (M : Matrix X Y ℤ)
    (binary : ∀ x y,M x y=0 ∨ M x y=1) :
    Nonempty (Dictionary M (M.map (Int.castRingHom ℝ)).rank) := by
  classical
  obtain ⟨f,a,rep⟩ := SparseBooleanDictionary.basis M binary
  exact ⟨⟨fun x i ↦ decide (M x (f i)=1),a,fun x y ↦ by
    simpa only [CubeSliceCount.value,decide_eq_true_eq] using rep x y⟩⟩

/-- Labels whose chosen representation uses more than k coordinates. -/
def hard {d : ℕ} {P : Finset X} {Q : Finset Y} {N : Matrix P Q ℤ}
    (B : Dictionary N d) (k : ℕ) : Finset Y := by
  classical
  exact (univ.filter (fun y : Q ↦ k < (active (B.coeff y)).card)).map (Function.Embedding.subtype _)

theorem hard_subset {d : ℕ} {P : Finset X} {Q : Finset Y} {N : Matrix P Q ℤ}
    (B : Dictionary N d) (k : ℕ) : hard B k ⊆ Q := by
  intro y hy
  obtain ⟨z,_,rfl⟩ := mem_map.mp hy
  exact z.property

theorem hard_iff {d : ℕ} {P : Finset X} {Q : Finset Y} {N : Matrix P Q ℤ}
    (B : Dictionary N d) (k : ℕ) (y : Q) :
    y.val ∈ hard B k ↔ k < (active (B.coeff y)).card := by
  classical
  constructor
  · intro hy
    obtain ⟨z,hz,eqn⟩ := mem_map.mp hy
    have same : z=y := Subtype.ext eqn
    exact same ▸ (mem_filter.mp hz).2
  · intro h
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

/-- Thick columns automatically see a small fraction of the cube on their
own active coordinates, including when the other coordinates are correlated. -/
theorem thin_projection {d : ℕ} {P : Finset X} {Q : Finset Y} {N : Matrix P Q ℤ}
    (binary : ∀ x y,N x y=0 ∨ N x y=1) (B : Dictionary N d) (H : ℕ)
    (y : Q) (member : y.val ∈ hard B (LocalCubeProtocol.width H)) :
    H*(projected B.bits (active (B.coeff y))).card < 2^(active (B.coeff y)).card := by
  have big := (hard_iff B _ y).mp member
  by_contra! dense
  have cap := LocalCubeProtocol.support_bound B.bits (B.coeff y) 0 1 H (fun x ↦ by
    rw [←B.represents]
    rcases binary x y with h|h <;> simp [h]) dense
  unfold LocalCubeProtocol.width at big
  omega

def cost (k r : ℕ) := k*(Nat.clog 2 (r+1)+1)+1

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
/-- Column naming on the entire easy slab. -/
theorem slab (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (d k : ℕ) (B : Dictionary (sectionMatrix M P Q) d) :
    Works M P (Q \ hard B k) (cost k d) := by
  classical
  let col (y : ↥(Q \ hard B k)) : Q := ⟨y.val,(mem_sdiff.mp y.property).1⟩
  obtain ⟨p,hp,ok⟩ := SparseBooleanDictionary.protocol (sectionMatrix M P (Q \ hard B k))
    (fun x y ↦ binary x.val y.val) B.bits (fun y ↦ B.coeff (col y))
    (fun x y ↦ B.represents x (col y)) k (fun y ↦ by
      have absent := (mem_sdiff.mp y.property).2
      exact le_of_not_gt (fun gt ↦ absent ((hard_iff B k (col y)).mpr gt)))
  exact ⟨p,by simpa only [Fintype.card_fin,cost] using hp,ok⟩

/-- Either an independently cheap terminal is available, or appropriate
dictionaries on both sides make the simultaneous hard core lose rank. -/
def Drops (M : Matrix X Y ℤ) (k c : ℕ) : Prop :=
  ∀ (P : Finset X) (Q : Finset Y), 1 < rk ℝ M P Q → Works M P Q c ∨
    ∃ (B : Dictionary (sectionMatrix M P Q) (rk ℝ M P Q))
      (A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q)),
      rk ℝ M (hard A k) (hard B k) < rk ℝ M P Q

omit [DecidableEq X] [DecidableEq Y] in
private theorem within (M : Matrix X Y ℤ) (P : Finset X) (Q : Finset Y) (k : ℕ) :
    cost k (rk ℝ M P Q) ≤ cost k (M.map (Int.castRingHom ℝ)).rank := by
  have le := IntegerRankReduction.submatrix_le (M.map (Int.castRingHom ℝ))
    (Subtype.val : P → X) (Subtype.val : Q → Y)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.succ_le_succ
    (Nat.clog_mono_right 2 (Nat.succ_le_succ le)))) 1

/-- Both discarded slabs fit the cost evaluated at the global rank. -/
theorem cut (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (P : Finset X) (Q : Finset Y) (k : ℕ)
    (B : Dictionary (sectionMatrix M P Q) (rk ℝ M P Q))
    (A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q))
    (next : Finset X → Finset Y → Prop) (hnext : next (hard A k) (hard B k)) :
    HardCorePeeling.Cut M (cost k (M.map (Int.castRingHom ℝ)).rank) P Q next := by
  classical
  refine ⟨hard A k,hard_subset ..,hard B k,hard_subset ..,?_,?_,hnext⟩
  · obtain ⟨p,hp,ok⟩ := slab M.transpose (fun y x ↦ binary x y) Q P _ k A
    exact ⟨ResidueProtocol.swap p,by
      rw [ResidueProtocol.swap_cost]
      exact hp.trans (within M P Q k),
      fun x y ↦ (ResidueProtocol.swap_eval ..).trans (ok y x)⟩
  · obtain ⟨p,hp,ok⟩ := slab M binary P Q _ k B
    exact ⟨p,hp.trans (within M P Q k),ok⟩

/-- A loss of one ordinary rank is enough; only the indices of the two
exit stages and a single terminal protocol need be communicated. -/
theorem protocol (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (k c : ℕ) (drops : Drops M k c) :
    ∃ p : Protocol X Y, p.cost ≤ 2*Nat.clog 2 (2*((M.map (Int.castRingHom ℝ)).rank-1)+1) +
      max (max c (cost k (M.map (Int.castRingHom ℝ)).rank)) 2 ∧ ∀ x y,p.eval x y=M x y := by
  classical
  apply HardCorePeeling.strict_protocol M binary (max c (cost k (M.map (Int.castRingHom ℝ)).rank))
  intro P Q hi
  rcases drops P Q hi with stop|⟨B,A,down⟩
  · exact Or.inl (CentroidProtocol.restrict_works M stop (Subset.refl _) (Subset.refl _) (Nat.le_max_left ..))
  · right
    obtain ⟨U,hU,V,hV,left,right,loss⟩ := cut M binary P Q k B A (fun U V ↦ rk ℝ M U V < rk ℝ M P Q) down
    refine ⟨U,hU,V,hV,?_,?_,loss⟩
    · exact CentroidProtocol.restrict_works M left (Subset.refl _) (Subset.refl _) (Nat.le_max_right ..)
    · exact CentroidProtocol.restrict_works M right (Subset.refl _) (Subset.refl _) (Nat.le_max_right ..)

/-- Failure forces one hard section on which every pair of dictionaries
leaves a core of the full section rank. The same core is thin on both sides
at the support-density threshold. -/
theorem obstruction (M : Matrix X Y ℤ) (binary : ∀ x y,M x y=0 ∨ M x y=1)
    (k c : ℕ) (fails : ¬ ∃ p : Protocol X Y,
      p.cost ≤ 2*Nat.clog 2 (2*((M.map (Int.castRingHom ℝ)).rank-1)+1) +
        max (max c (cost k (M.map (Int.castRingHom ℝ)).rank)) 2 ∧ ∀ x y,p.eval x y=M x y) :
    ∃ (P : Finset X) (Q : Finset Y), 1 < rk ℝ M P Q ∧ ¬Works M P Q c ∧
      ∀ (B : Dictionary (sectionMatrix M P Q) (rk ℝ M P Q))
        (A : Dictionary (sectionMatrix M.transpose Q P) (rk ℝ M P Q)),
        rk ℝ M (hard A k) (hard B k) = rk ℝ M P Q := by
  classical
  have bad : ¬Drops M k c := fun drop ↦ fails (protocol M binary k c drop)
  unfold Drops at bad
  push_neg at bad
  obtain ⟨P,Q,hi,hc,hall⟩ := bad
  refine ⟨P,Q,hi,hc,fun B A ↦ le_antisymm ?_ (hall B A)⟩
  let f (x : hard A k) : P := ⟨x.val,hard_subset A k x.property⟩
  let g (y : hard B k) : Q := ⟨y.val,hard_subset B k y.property⟩
  exact IntegerRankReduction.submatrix_le (sectionMatrix (M.map (Int.castRingHom ℝ)) P Q) f g

end
end LogRank.LocalCubePeeling
