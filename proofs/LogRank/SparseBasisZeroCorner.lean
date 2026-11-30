import Mathlib.Data.Sym.Card
import proofs.LogRank.BasisErrorPatterns
import proofs.LogRank.ApproximateBlockCorners

/-! A sparse nonnegative integer matrix has a large zero rectangle when its
mean times its rank is small. The row loss counts sparse basis supports and
the values on those supports. -/

namespace LogRank.SparseBasisZeroCorner

open Finset Matrix BasisErrorPatterns

private theorem half_succ {U : Type*} [Fintype U] (f : U → ℕ) (c : ℕ)
    (average : 2*(∑ u,f u) ≤ (c+1)*Fintype.card U) :
    Fintype.card U ≤ 2*(univ.filter (fun u ↦ f u≤c)).card := by
  let G := univ.filter (fun u ↦ f u ≤ c)
  let B := univ.filter (fun u ↦ ¬f u ≤ c)
  have partition : G.card+B.card=Fintype.card U := (filter_card_add_filter_neg_card_eq_card _).trans card_univ
  have cost : (c+1)*B.card ≤ ∑ u,f u := calc
    _ = ∑ _u∈B,(c+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ u∈B,f u := sum_le_sum (fun u hu ↦ by have h := (mem_filter.mp hu).2; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  have hc : (c+1)*(2*B.card) ≤ (c+1)*Fintype.card U := by nlinarith
  have twice := Nat.le_of_mul_le_mul_left hc (Nat.succ_pos c)
  change Fintype.card U ≤ 2*G.card
  omega

theorem half_nat {U : Type*} [Fintype U] (f : U → ℕ) (c : ℕ)
    (average : 2*(∑ u,f u) ≤ c*Fintype.card U) :
    Fintype.card U ≤ 2*(univ.filter (fun u ↦ f u≤c)).card :=
  half_succ f c (average.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- First discard columns with high support density, then rows that contain
fewer than half zeros on the surviving columns. -/
theorem select_rows_cols_mass (R : Matrix X Y ℤ) (a d : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (nonneg : ∀ x y,0≤R x y)
    (mean : d*(∑ x,∑ y,(R x y).toNat) ≤ a*(Fintype.card X*Fintype.card Y)) :
    ∃ H : Finset X,∃ G : Finset Y,Fintype.card X ≤ 2*H.card ∧ Fintype.card Y ≤ 2*G.card ∧
      (∀ y∈G,(∑ x,(R x y).toNat) ≤ (2*a*Fintype.card X)/d) ∧
      ∀ x∈H,G.card ≤ 2*(G.filter (fun y ↦ R x y=0)).card := by
  classical
  let N := Fintype.card X
  let m := Fintype.card Y
  let W := ∑ x,∑ y,(R x y).toNat
  let col (y : Y) := ∑ x,(R x y).toNat
  have indicator (x : X) (y : Y) : (if R x y≠0 then 1 else 0) ≤ (R x y).toNat := by
    split <;> have h := nonneg x y <;> omega
  have sum_col : ∑ y,col y ≤ W := (Finset.sum_comm : (∑ y,∑ x,(R x y).toNat) = W).le
  let G := univ.filter (fun y ↦ d*col y≤2*a*N)
  have colAvg : 2*(∑ y,d*col y)≤(2*a*N)*m := by
    rw [← Finset.mul_sum]
    have h := (Nat.mul_le_mul_left d sum_col).trans mean
    change d * (∑ y,col y) ≤ a*(N*m) at h
    nlinarith only [h]
  have gmass : m≤2*G.card := half_nat _ _ colAvg
  have col_lim (y : Y) (hy : y∈G) : col y≤(2*a*N)/d :=
    (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact (mem_filter.mp hy).2)
  let deg (x : X) := (G.filter (fun y ↦ R x y≠0)).card
  have sum_deg : ∑ x,deg x ≤ W := by
    apply sum_le_sum
    intro x _
    calc
      deg x = ∑ y∈G,if R x y≠0 then 1 else 0 := by simp only [deg,Finset.sum_boole,Nat.cast_id]
      _ ≤ ∑ y∈G,(R x y).toNat := sum_le_sum (fun y _ ↦ indicator x y)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  have small : 8*W ≤ N*m := by
    apply Nat.le_of_mul_le_mul_left (c:=d) _ pos
    calc
      d*(8*W) = 8*(d*W) := by ring
      _ ≤ 8*(a*(N*m)) := Nat.mul_le_mul_left 8 mean
      _ = (8*a)*(N*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ sparse
  have rowAvg : 2*(∑ x,2*deg x)≤G.card*N := by
    rw [← Finset.mul_sum]
    have h := small.trans (Nat.mul_le_mul_left N gmass)
    nlinarith only [h,sum_deg]
  let H := univ.filter (fun x ↦ 2*deg x ≤ G.card)
  refine ⟨H,G,half_nat _ _ rowAvg,gmass,col_lim,?_⟩
  intro x hx
  have le : 2*deg x≤G.card := (mem_filter.mp hx).2
  have part := filter_card_add_filter_neg_card_eq_card (s:=G) (fun y ↦ R x y=0)
  change (G.filter (fun y ↦ R x y=0)).card + deg x = G.card at part
  omega


theorem select_rows_cols (R : Matrix X Y ℤ) (a d : ℕ) (pos : 0<d) (sparse : 8*a≤d)
    (nonneg : ∀ x y,0≤R x y)
    (mean : d*(∑ x,∑ y,(R x y).toNat) ≤ a*(Fintype.card X*Fintype.card Y)) :
    ∃ H : Finset X,∃ G : Finset Y,Fintype.card X ≤ 2*H.card ∧ Fintype.card Y ≤ 2*G.card ∧
      (∀ y∈G,(univ.filter (fun x ↦ R x y≠0)).card ≤ (2*a*Fintype.card X)/d) ∧
      ∀ x∈H,G.card ≤ 2*(G.filter (fun y ↦ R x y=0)).card := by
  classical
  obtain ⟨H,G,hH,hG,thin,zeros⟩ := select_rows_cols_mass R a d pos sparse nonneg mean
  refine ⟨H,G,hH,hG,?_,zeros⟩
  intro y hy
  apply le_trans _ (thin y hy)
  calc
    _ = ∑ x,if R x y≠0 then 1 else 0 := by simp only [sum_boole,Nat.cast_id]
    _ ≤ _ := sum_le_sum (fun x _ ↦ by split <;> have h := nonneg x y <;> omega)

/-- Sparse support alone gives the two initial half-density selections for
entries in any pointed type with decidable equality. -/
theorem select_support_rows_cols {F : Type*} [Zero F] [DecidableEq F] (M : Matrix X Y F) (a d : ℕ)
    (pos : 0<d) (sparse : 8*a≤d)
    (mean : d*(∑ x,∑ y,if M x y=0 then (0:ℕ) else 1) ≤ a*(Fintype.card X*Fintype.card Y)) :
    ∃ H : Finset X,∃ G : Finset Y,Fintype.card X ≤ 2*H.card ∧ Fintype.card Y ≤ 2*G.card ∧
      (∀ y∈G,(univ.filter (fun x ↦ M x y≠0)).card ≤ (2*a*Fintype.card X)/d) ∧
      ∀ x∈H,G.card ≤ 2*(G.filter (fun y ↦ M x y=0)).card := by
  classical
  let R : Matrix X Y ℤ := fun x y ↦ if M x y=0 then 0 else 1
  have cast (x : X) (y : Y) : (R x y).toNat = (if M x y=0 then 0 else 1) := by
    by_cases h : M x y=0 <;> simp [R,h]
  have nn (x : X) (y : Y) : 0≤R x y := by by_cases h : M x y=0 <;> simp [R,h]
  have zero (x : X) (y : Y) : R x y=0 ↔ M x y=0 := by by_cases h : M x y=0 <;> simp [R,h]
  obtain ⟨H,G,hmass,gmass,thin,many⟩ := select_rows_cols R a d pos sparse nn (by simpa only [cast] using mean)
  exact ⟨H,G,hmass,gmass,by simpa only [ne_eq,zero] using thin,by simpa only [zero] using many⟩

private theorem largest {U V : Type*} [Fintype V] [Nonempty V] (P : Finset U) (f : U → V) :
    ∃ v : V,∃ L ⊆ P,(∀ x∈L,f x=v) ∧ P.card≤Fintype.card V*L.card := by
  classical
  let fiber (v : V) := P.filter (fun x ↦ f x=v)
  obtain ⟨v,_,best⟩ := univ.exists_max_image (fun u ↦ (fiber u).card) univ_nonempty
  refine ⟨v,fiber v,filter_subset ..,fun _ hx ↦ (mem_filter.mp hx).2,?_⟩
  calc
    _ = ∑ u,(fiber u).card := card_eq_sum_card_fiberwise (s:=P) (t:=univ) (f:=f) (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ _ : V,(fiber v).card := sum_le_sum best
    _ = _ := by simp

/-- Sparse support and an independent entry bound m yield a zero rectangle.
Only the k potentially nonzero basis entries contribute an alphabet factor. -/
theorem support_corner [Nonempty X] (R : Matrix X Y ℤ) (s m k a d : ℕ) (pos : 0<d)
    (sparse : 8*a≤d) (nonneg : ∀ x y,0≤R x y) (bounded : ∀ x y,R x y≤m)
    (rank : (R.map (Int.castRingHom ℝ)).rank ≤ s)
    (mean : d*(∑ x,∑ y,if R x y=0 then (0:ℕ) else 1) ≤ a*(Fintype.card X*Fintype.card Y))
    (budget : 8*a*s ≤ (k+1)*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤4*volume s k*(m+1)^k*L.card ∧
      Fintype.card Y≤4*Q.card ∧ ∀ x∈L,∀ y∈Q,R x y=0 := by
  classical
  obtain ⟨H,G,hmass,gmass,thin,many_zeros⟩ := select_support_rows_cols R a d pos sparse mean
  let M := R.map (Int.castRingHom ℝ)
  let C := M.submatrix (Subtype.val : H→X) (Subtype.val : G→Y)
  let A := C.transpose
  have rle : A.rank ≤ s := (Matrix.rank_transpose C).le.trans ((IntegerRankReduction.submatrix_le M ..).trans rank)
  obtain ⟨coord,spans⟩ := ProfileProtocol.spanning_rows A
  let e := (2*a*Fintype.card X)/d
  let E (j : Fin A.rank) := univ.filter (fun x : H ↦ R x.val (coord j).val≠0)
  have small (j : Fin A.rank) : (E j).card ≤ e := by
    let V := univ.filter (fun x ↦ R x (coord j).val≠0)
    let f (x : E j) : V := ⟨x.val.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.property).2⟩⟩
    have inject : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : V ↦ z.val) h))
    have low : (E j).card ≤ V.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inject
    exact low.trans (thin _ (coord j).property)
  have lim : 2*Fintype.card (Fin A.rank)*e≤(k+1)*Fintype.card H := by
    have floor : e*d≤2*a*Fintype.card X := Nat.div_mul_le_self ..
    have bound : 4*s*e≤(k+1)*Fintype.card X := by
      apply Nat.le_of_mul_le_mul_right (c:=d) _ pos
      calc
        4*s*e*d = 4*s*(e*d) := by ring
        _ ≤ 4*s*(2*a*Fintype.card X) := Nat.mul_le_mul_left _ floor
        _ = (8*a*s)*Fintype.card X := by ring
        _ ≤ ((k+1)*d)*Fintype.card X := Nat.mul_le_mul_right _ budget
        _ = _ := by ring
    have limH := bound.trans (Nat.mul_le_mul_left (k+1) hmass)
    rw [Fintype.card_fin,Fintype.card_coe]
    have rs := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 2 rle)
    nlinarith only [rs,limH]
  obtain ⟨_,D,P,kD,mass,maskP⟩ := select (fun _ : H ↦ ()) E e k 1 (by simp) small lim
  rw [Fintype.card_coe,Fintype.card_fin] at mass
  let values (x : H) (j : D) : Fin (m+1) := ⟨(R x.val (coord j.val).val).toNat,by have h := bounded x.val (coord j.val).val; omega⟩
  obtain ⟨v,F,sub,vals,fmass⟩ := largest P values
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at fmass
  have plen : P.card≤(m+1)^k*F.card := fmass.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) kD))
  have vol := volume_mono rle k
  have density : Fintype.card X≤4*volume s k*(m+1)^k*F.card := calc
    _ ≤ 2*H.card := hmass
    _ ≤ 2*(2*1*volume A.rank k*P.card) := Nat.mul_le_mul_left _ mass
    _ ≤ 2*(2*1*volume s k*((m+1)^k*F.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ vol) plen)
    _ = _ := by ring
  have inhabited : F.Nonempty := by
    apply Finset.card_ne_zero.mp
    intro q
    rw [q,Nat.mul_zero] at density
    exact (Nat.not_lt_of_ge density) Fintype.card_pos
  obtain ⟨z,hz⟩ := inhabited
  let L := F.map (Function.Embedding.subtype _)
  let Q := G.filter (fun y ↦ R z.val y=0)
  refine ⟨L,Q,by simpa only [L,card_map] using density,?_,?_⟩
  · have h := many_zeros z.val z.property
    change G.card≤2*Q.card at h
    omega
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    have basis_eq (j : Fin A.rank) : R u.val (coord j).val = R z.val (coord j).val := by
      by_cases active : j∈D
      · have entry := congrArg Fin.val (congrFun ((vals u hu).trans (vals z hz).symm) (⟨j,active⟩ : D))
        change (R u.val (coord j).val).toNat = (R z.val (coord j).val).toNat at entry
        have uu := nonneg u.val (coord j).val
        have zz := nonneg z.val (coord j).val
        omega
      · have zero (l : H) (hl : l∈F) : R l.val (coord j).val=0 := by
          by_cases eqn : R l.val (coord j).val = 0
          · exact eqn
          · apply False.elim (active _)
            rw [← (maskP l (sub hl)).2,mem_mask]
            exact mem_filter.mpr ⟨mem_univ _,eqn⟩
        rw [zero u hu,zero z hz]
    let V : Submodule ℝ (H→ℝ) := LinearMap.eqLocus
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : H ↦ ℝ) u) (LinearMap.proj z)
    have ok (j : Fin A.rank) : A.row (coord j)∈V := by
      change (R u.val (coord j).val : ℝ) = (R z.val (coord j).val : ℝ)
      exact_mod_cast basis_eq j
    have eqn := spans V ok (⟨y,(mem_filter.mp hy).1⟩ : G)
    change (R u.val y : ℝ)=(R z.val y : ℝ) at eqn
    have eqn' : R u.val y = R z.val y := by exact_mod_cast eqn
    exact eqn'.trans (mem_filter.mp hy).2

/-- A bounded nonnegative integer matrix has support density at most its mean. -/
theorem corner [Nonempty X] (R : Matrix X Y ℤ) (s k a d : ℕ) (pos : 0<d)
    (sparse : 8*a≤d) (nonneg : ∀ x y,0≤R x y) (bounded : ∀ x y,R x y≤s)
    (rank : (R.map (Int.castRingHom ℝ)).rank ≤ s)
    (mean : d*(∑ x,∑ y,(R x y).toNat) ≤ a*(Fintype.card X*Fintype.card Y))
    (budget : 8*a*s ≤ (k+1)*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤4*volume s k*(s+1)^k*L.card ∧
      Fintype.card Y≤4*Q.card ∧ ∀ x∈L,∀ y∈Q,R x y=0 := by
  apply support_corner R s s k a d pos sparse nonneg bounded rank _ budget
  apply le_trans _ mean
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  by_cases h : R x y=0 <;> simp only [h,if_true,if_false,Int.toNat_zero,Nat.zero_le]
  have nn := nonneg x y
  omega

/-- Pad a vector of nonnegative weights to a multiset of exactly k entries.
Its multiplicities at the original labels recover all weights. -/
private def pack {J : Type*} [Fintype J] (w : J → ℕ) (k : ℕ) (light : ∑ j,w j ≤ k) : Sym (Option J) k :=
  ⟨(∑ j,Multiset.replicate (w j) (some j)) + Multiset.replicate (k-∑ j,w j) none,by
    simp only [Multiset.card_add,Multiset.card_sum,Multiset.card_replicate]; omega⟩

private theorem unpack {J : Type*} [Fintype J] [DecidableEq J] (w : J→ℕ) (k : ℕ) (light : ∑ j,w j≤k) (j : J) :
    (pack w k light).val.count (some j) = w j := by
  simp [pack,Multiset.count_sum',Multiset.count_replicate]

/-- A convenient upper bound on the number of nonnegative q-tuples with
sum at most k, including the cases q=0 or k=0. -/
theorem choose_le_pow (s k : ℕ) : (s+k).choose k ≤ (s+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have factor : s+k+1 ≤ (s+1)*(k+1) := by nlinarith
    have step : (s+(k+1)).choose (k+1) ≤ (s+k).choose k * (s+1) := by
      apply Nat.le_of_mul_le_mul_right (c:=k+1) _ (Nat.succ_pos k)
      calc
        _ = (s+k+1)*(s+k).choose k := (Nat.succ_mul_choose_eq (s+k) k).symm
        _ ≤ ((s+1)*(k+1))*(s+k).choose k := Nat.mul_le_mul_right _ factor
        _ = _ := by ring
    exact step.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih)

/-- Total mass on a spanning set of columns bounds the entire tuple of
integer basis entries. The row loss counts multisets of size k over s+1
symbols, and individual entries of R may be arbitrarily large. -/
theorem mass_corner [Nonempty X] (R : Matrix X Y ℤ) (s k a d : ℕ) (pos : 0<d)
    (sparse : 8*a≤d) (nonneg : ∀ x y,0≤R x y)
    (rank : (R.map (Int.castRingHom ℝ)).rank ≤ s)
    (mean : d*(∑ x,∑ y,(R x y).toNat) ≤ a*(Fintype.card X*Fintype.card Y))
    (budget : 8*a*s ≤ (k+1)*d) :
    ∃ L : Finset X,∃ Q : Finset Y,Fintype.card X≤4*(s+k).choose k*L.card ∧
      Fintype.card Y≤4*Q.card ∧ ∀ x∈L,∀ y∈Q,R x y=0 := by
  classical
  obtain ⟨H,G,hmass,gmass,thin,many_zeros⟩ := select_rows_cols_mass R a d pos sparse nonneg mean
  let M := R.map (Int.castRingHom ℝ)
  let C := M.submatrix (Subtype.val : H→X) (Subtype.val : G→Y)
  let A := C.transpose
  have rle : A.rank ≤ s := (Matrix.rank_transpose C).le.trans ((IntegerRankReduction.submatrix_le M ..).trans rank)
  obtain ⟨coord,spans⟩ := ProfileProtocol.spanning_rows A
  let e := (2*a*Fintype.card X)/d
  let weight (x : H) (j : Fin A.rank) := (R x.val (coord j).val).toNat
  let total (x : H) := ∑ j,weight x j
  have light_col (j : Fin A.rank) : (∑ x : H, weight x j) ≤ e := calc
    _ = ∑ x∈H,(R x (coord j).val).toNat := Finset.sum_coe_sort H _
    _ ≤ ∑ x,(R x (coord j).val).toNat := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ ≤ e := thin _ (coord j).property
  have charge : (∑ x,total x) ≤ A.rank*e := calc
    _ = ∑ j,∑ x,weight x j := sum_comm
    _ ≤ ∑ _ : Fin A.rank,e := sum_le_sum (fun j _ ↦ light_col j)
    _ = _ := by simp
  have lim : 2*(∑ x,total x)≤(k+1)*Fintype.card H := by
    have floor : e*d≤2*a*Fintype.card X := Nat.div_mul_le_self ..
    have bound : 4*s*e≤(k+1)*Fintype.card X := by
      apply Nat.le_of_mul_le_mul_right (c:=d) _ pos
      calc
        4*s*e*d = 4*s*(e*d) := by ring
        _ ≤ 4*s*(2*a*Fintype.card X) := Nat.mul_le_mul_left _ floor
        _ = (8*a*s)*Fintype.card X := by ring
        _ ≤ ((k+1)*d)*Fintype.card X := Nat.mul_le_mul_right _ budget
        _ = _ := by ring
    have toH := bound.trans (Nat.mul_le_mul_left (k+1) hmass)
    have toS := charge.trans (Nat.mul_le_mul_right e rle)
    rw [Fintype.card_coe]
    nlinarith only [toS,toH]
  let P := univ.filter (fun x : H ↦ total x≤k)
  have denseP : H.card≤2*P.card := by simpa only [Fintype.card_coe] using half_succ total k lim
  let code (x : H) : Sym (Option (Fin A.rank)) k :=
    if h : total x≤k then pack (weight x) k h else Sym.replicate k none
  obtain ⟨v,F,sub,constant,cardF⟩ := largest P code
  have alphabet : Fintype.card (Sym (Option (Fin A.rank)) k) = (A.rank+k).choose k := by
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    congr 1
    omega
  rw [alphabet] at cardF
  have cap := Nat.choose_le_choose k (Nat.add_le_add_right rle k)
  have density : Fintype.card X ≤ 4*(s+k).choose k*F.card := calc
    _ ≤ 2*H.card := hmass
    _ ≤ 2*(2*P.card) := Nat.mul_le_mul_left _ denseP
    _ ≤ 2*(2*((s+k).choose k*F.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (cardF.trans (Nat.mul_le_mul_right _ cap)))
    _ = _ := by ring
  have nonempty : F.Nonempty := by
    apply Finset.card_ne_zero.mp
    intro q
    rw [q,Nat.mul_zero] at density
    exact (Nat.not_lt_of_ge density) Fintype.card_pos
  obtain ⟨z,hz⟩ := nonempty
  let L := F.map (Function.Embedding.subtype _)
  let Q := G.filter (fun y ↦ R z.val y=0)
  refine ⟨L,Q,by simpa only [L,card_map] using density,?_,?_⟩
  · have h := many_zeros z.val z.property
    change G.card≤2*Q.card at h
    omega
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    have recover (l : H) (hl : l∈F) (j : Fin A.rank) : (code l).val.count (some j) = weight l j := by
      have light : total l≤k := (mem_filter.mp (sub hl)).2
      simp only [code,dif_pos light]
      exact unpack (weight l) k light j
    have basis_eq (j : Fin A.rank) : R u.val (coord j).val=R z.val (coord j).val := by
      have h : weight u j=weight z j := by rw [← recover u hu j,← recover z hz j,constant u hu,constant z hz]
      change (R u.val (coord j).val).toNat = (R z.val (coord j).val).toNat at h
      have nn1 := nonneg u.val (coord j).val
      have nn2 := nonneg z.val (coord j).val
      omega
    let V : Submodule ℝ (H→ℝ) := LinearMap.eqLocus
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : H ↦ ℝ) u) (LinearMap.proj z)
    have ok (j : Fin A.rank) : A.row (coord j)∈V := by
      change (R u.val (coord j).val : ℝ) = (R z.val (coord j).val : ℝ)
      exact_mod_cast basis_eq j
    have eqn := spans V ok (⟨y,(mem_filter.mp hy).1⟩ : G)
    change (R u.val y : ℝ)=(R z.val y : ℝ) at eqn
    have eqn' : R u.val y = R z.val y := by exact_mod_cast eqn
    exact eqn'.trans (mem_filter.mp hy).2

end LogRank.SparseBasisZeroCorner
