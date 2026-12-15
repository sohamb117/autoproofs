import proofs.LogRank.LineCubeSpan
import proofs.LogRank.AffineLineMatrix
import proofs.LogRank.LinePacking
import proofs.LogRank.RankProductDeficit

/-! A dense subset of masked line labels spans almost all point coordinates
over every field. Applying this to both factors gives an obstruction to
large rank-reducing rectangles without any local structural assumption. -/

namespace LogRank.AffineLineDensity

open Matrix Finset AffineLineMatrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Field F] in
@[simp] theorem word_card (A : Finset (Line F)) :
    Fintype.card (Word F A)=A.card*2^(Fintype.card F) := by
  simp only [Word,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool]

theorem side (K : Type*) [Field K] (A : Finset (Line F)) (P : Finset (Word F A))
    (f : ℕ) (rich : (Fintype.card F)^2≤3*A.card)
    (dense : Fintype.card (Word F A)≤f*P.card) :
    (Fintype.card F)^2 ≤ ((feature K A).submatrix (Subtype.val : P→_) id).rank+
      (8*f+2)*(Fintype.card F) := by
  classical
  let m := Fintype.card F
  have hm : 0<m := Fintype.card_pos
  obtain ⟨J,hJ,count⟩ := LineCubeSpan.cube_bound_submatrix (K:=K) (slots A) P
  let k (l : A) := (J∩support l.val).card
  let G := Finset.univ.filter (fun l : A ↦ m-(f+1)≤k l)
  have cap (l : A) : k l≤m := (Finset.card_le_card Finset.inter_subset_right).trans_eq (support_card _)
  change P.card ≤ ∑ l : A,2^(k l) at count
  have all : (Finset.univ : Finset A).card*2^m ≤ f*∑ l : A,2^(k l) := by
    simpa only [word_card,Finset.card_univ,Fintype.card_coe,m,k] using dense.trans (Nat.mul_le_mul_left f count)
  have scale : 2*f≤2^(f+1) := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n:=f)).le
  have freq : A.card ≤ 2*f*G.card := by
    simpa only [G,Finset.card_univ,Fintype.card_coe] using
      LinePacking.good_lines (Finset.univ : Finset A) k m (f+1) f (fun l _ ↦ cap l) scale all
  have abundance : m^2≤(6*f)*G.card := by
    have := Nat.mul_le_mul_left 3 freq
    change m^2 ≤ 3*A.card at rich
    nlinarith
  have nonempty : 0<G.card := by
    by_contra h
    have zero : G.card=0 := by omega
    rw [zero,Nat.mul_zero] at abundance
    nlinarith
  have packed := LinePacking.estimate G J (fun l : A ↦ support l.val) m (f+1) nonempty
    (fun i _ ↦ (support_card _).le)
    (fun i _ j _ ne ↦ inter_card_le_one _ _ (fun eq ↦ ne (Subtype.ext eq)))
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  have small : J.card≤m^2 := by
    simpa only [m,Fintype.card_prod,pow_two] using (Finset.card_le_univ J)
  have bound := LinePacking.deficit _ _ _ _ _ nonempty small abundance packed
  rw [hJ] at bound
  convert bound using 1
  ring

/-- Balanced directions guarantee enough distinct lines to apply the
one-sided estimate to both players. -/
theorem rectangle (K : Type*) [Field K] (A B : Finset (Line F))
    (P : Finset (Word F A)) (Q : Finset (Word F B)) (f : ℕ)
    (ra : (Fintype.card F)^2≤3*A.card) (rb : (Fintype.card F)^2≤3*B.card)
    (dense : Fintype.card (Word F A)*Fintype.card (Word F B)≤f*(P.card*Q.card)) :
    (Fintype.card F)^2≤
      (RankCutProtocol.sectionMatrix ((matrix A B).map (Int.castRingHom K)) P Q).rank+
        (16*f+4)*Fintype.card F := by
  let m := Fintype.card F
  let X := Fintype.card (Word F A)
  let Y := Fintype.card (Word F B)
  have hm : 0<m := Fintype.card_pos
  have pos (U : Finset (Line F)) (h : m^2≤3*U.card) : 0<Fintype.card (Word F U) := by
    rw [word_card]
    have : 0<U.card := by nlinarith
    positivity
  have row : X≤f*P.card := by
    apply Nat.le_of_mul_le_mul_right (c:=Y) _ (pos B rb)
    change X*Y≤_ at dense
    exact dense.trans ((Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ Q)))
  have col : Y≤f*Q.card := by
    apply Nat.le_of_mul_le_mul_left (c:=X) _ (pos A ra)
    have cap := Nat.mul_le_mul_right (f*Q.card) (Finset.card_le_univ P)
    change X*Y≤_ at dense
    nlinarith
  have hr := side K A P f ra row
  have hc := side K B Q f rb col
  let L := (feature K A).submatrix (Subtype.val : P→_) id
  let R := (feature K B).submatrix (Subtype.val : Q→_) id
  have both := RankProductDeficit.product L R.transpose
  rw [Matrix.rank_transpose,Fintype.card_prod,←pow_two] at both
  rw [section_eq]
  change m^2≤(L*R.transpose).rank+(16*f+4)*m
  change m^2≤L.rank+(8*f+2)*m at hr
  change m^2≤R.rank+(8*f+2)*m at hc
  change L.rank+R.rank≤m^2+(L*R.transpose).rank at both
  nlinarith

end LogRank.AffineLineDensity
