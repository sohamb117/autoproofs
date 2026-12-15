import proofs.LogRank.AffineLineDensity
import proofs.LogRank.DensePrimeProtocol
import Mathlib.Data.Nat.Prime.Infinite

/-! The unrestricted-prime hereditary corner test fails at every fixed
density, fractional loss, and terminal rank, already at the root of an
explicit binary matrix. Half-rank corners have relative area O(1/√r). -/

namespace LogRank.AffineCornerBarrier

open Matrix Finset AffineLineMatrix AffineLineDensity RankCutProtocol DensePrimeProtocol

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Split directions into two disjoint parts, each containing at least
one third of the available slopes. -/
theorem balanced (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ D E : Finset F, Disjoint D E ∧ D.Nonempty ∧ E.Nonempty ∧
      (Fintype.card F)^2≤3*(bySlopes D).card ∧ (Fintype.card F)^2≤3*(bySlopes E).card := by
  classical
  let m := Fintype.card F
  have hm : 1<m := Fintype.one_lt_card
  obtain ⟨D,sub,size⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset F)) (n:=m/2)
    (by simpa only [Finset.card_univ] using Nat.div_le_self m 2)
  let E := (Finset.univ : Finset F) \ D
  have partition : E.card+D.card=m := Finset.card_sdiff_add_card_eq_card sub |>.trans Finset.card_univ
  have da : m≤3*D.card := by omega
  have db : m≤3*E.card := by omega
  refine ⟨D,E,Finset.disjoint_sdiff,Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),?_,?_⟩
  · simpa only [bySlopes_card,pow_two,Nat.mul_assoc] using Nat.mul_le_mul_right m da
  · simpa only [bySlopes_card,pow_two,Nat.mul_assoc] using Nat.mul_le_mul_right m db

/-- A dense corner dropping a fraction 1/q over even one field forces
the reciprocal density f to be at least m/(20q). -/
theorem relative_drop (K : Type*) [Field K] (A B : Finset (Line F))
    (P : Finset (Word F A)) (Q : Finset (Word F B)) (f q : ℕ) (hf : 0<f) (hq : 0<q)
    (ra : (Fintype.card F)^2≤3*A.card) (rb : (Fintype.card F)^2≤3*B.card)
    (dense : Fintype.card (Word F A)*Fintype.card (Word F B)≤f*(P.card*Q.card))
    (drop : q*(sectionMatrix ((matrix A B).map (Int.castRingHom K)) P Q).rank≤
      (q-1)*(Fintype.card F)^2) :
    Fintype.card F≤20*q*f := by
  let m := Fintype.card F
  let s := (sectionMatrix ((matrix A B).map (Int.castRingHom K)) P Q).rank
  have hm : 0<m := Fintype.card_pos
  have low := rectangle K A B P Q f ra rb dense
  change m^2≤s+(16*f+4)*m at low
  change q*s≤(q-1)*m^2 at drop
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  change (k+1)*s≤k*m^2 at drop
  have first := Nat.mul_le_mul_left (k+1) low
  have small : (16*f+4)≤20*f := by omega
  have cap := Nat.mul_le_mul_right m (Nat.mul_le_mul_left (k+1) small)
  have scaled : m*m≤(20*(k+1)*f)*m := by nlinarith
  exact Nat.le_of_mul_le_mul_right scaled hm

/-- Every rank-halving rectangle has area at most 80/m of the matrix. -/
theorem half_area (K : Type*) [Field K] (A B : Finset (Line F))
    (P : Finset (Word F A)) (Q : Finset (Word F B))
    (large : 41≤Fintype.card F) (ra : (Fintype.card F)^2≤3*A.card) (rb : (Fintype.card F)^2≤3*B.card)
    (half : 2*(sectionMatrix ((matrix A B).map (Int.castRingHom K)) P Q).rank≤(Fintype.card F)^2) :
    Fintype.card F*(P.card*Q.card)≤80*(Fintype.card (Word F A)*Fintype.card (Word F B)) := by
  let m := Fintype.card F
  let f := (m-1)/40
  change 41≤m at large
  have pos : 0<f := by dsimp [f]; omega
  have small : 40*f<m := by dsimp [f]; omega
  have covers : m≤80*f := by dsimp [f]; omega
  have missing : ¬Fintype.card (Word F A)*Fintype.card (Word F B)≤f*(P.card*Q.card) := by
    intro dense
    have bound := relative_drop K A B P Q f 2 pos (by decide) ra rb dense (by simpa using half)
    change m≤40*f at bound
    omega
  have below := (Nat.lt_of_not_ge missing).le
  calc
    _ ≤ (80*f)*(P.card*Q.card) := Nat.mul_le_mul_right _ covers
    _ = 80*(f*(P.card*Q.card)) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ below

theorem fails_at_root (D E : Finset F) (hd : D.Nonempty) (he : E.Nonempty)
    (f q w : ℕ) (hf : 0<f) (hq : 0<q) (large : 20*q*f<Fintype.card F)
    (terminal : w<(Fintype.card F)^2)
    (ra : (Fintype.card F)^2≤3*(bySlopes D).card) (rb : (Fintype.card F)^2≤3*(bySlopes E).card) :
    ¬Corners (matrix (bySlopes D) (bySlopes E)) f q w := by
  classical
  let A := bySlopes D
  let B := bySlopes E
  let M := matrix A B
  have full (p : Nat.Primes) : primeRank p M Finset.univ Finset.univ=(Fintype.card F)^2 :=
    (((M.map (Int.castRingHom (ZMod p.val))).rank_submatrix (allEquiv _) (allEquiv _))).trans
      (rank_bySlopes (ZMod p.val) D E hd he)
  intro corners
  obtain ⟨P,_,Q,_,dense,p,drop⟩ := corners Finset.univ Finset.univ (fun p ↦ (full p).symm ▸ terminal)
  simp only [Finset.card_univ] at dense
  rw [full] at drop
  exact Nat.not_le_of_lt large (relative_drop (ZMod p.val) A B P Q f q hf hq ra rb dense drop)

theorem counterexamples (f q w n : ℕ) (hf : 0<f) (hq : 0<q) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ D E : Finset (ZMod p.val),
      Disjoint D E ∧ D.Nonempty ∧ E.Nonempty ∧
      ¬Corners (matrix (bySlopes D) (bySlopes E)) f q w := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max n (max w (20*q*f))+1)
  let primeLabel : Nat.Primes := ⟨p,prime⟩
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨D,E,disj,hd,he,ra,rb⟩ := balanced (ZMod p)
  have order : Fintype.card (ZMod p)=p := ZMod.card p
  have large : 20*q*f < p := by omega
  have wsmall : w<p := by omega
  refine ⟨primeLabel,by change n<p; omega,D,E,disj,hd,he,?_⟩
  apply fails_at_root D E hd he f q w hf hq (by rw [order]; exact large) _ ra rb
  rw [order]
  nlinarith [prime.two_le]

end LogRank.AffineCornerBarrier
