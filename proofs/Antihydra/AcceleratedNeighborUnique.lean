import proofs.Antihydra.AcceleratedNeighborOrbit

namespace Antihydra.AcceleratedNeighborUnique

open Finset AcceleratedFold AcceleratedFoldReduce AcceleratedFoldDigits AcceleratedNeighbor AcceleratedNeighborOrbit OrbitWindow
open private height_floor from proofs.Antihydra.Proof

private theorem stable_offset {d : ℕ} (hd : 0<d) (f : Fin d→ℕ) (hf : ∀i, f i≤2) :
    ∃ (g : Fin d→ℕ) (m : ℕ), Normalized g ∧ Nat.ModEq (modulus d) (value g) (value f) ∧
      ∀ i, f i=g i+m := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨j,_,hm⟩ := exists_min_image (univ : Finset (Fin d)) f univ_nonempty
  let g (i : Fin d) := f i-f j
  have eq (i : Fin d) : f i=g i+f j := by dsimp [g]; have := hm i (mem_univ i); omega
  refine ⟨g,f j,⟨fun i => (Nat.sub_le ..).trans (hf i),j,Nat.sub_self _⟩,?_,eq⟩
  have split : value f=value g+f j*modulus d := by
    unfold value
    rw [←weight_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [eq i,Nat.add_mul]
  rw [split]
  simp [Nat.ModEq]

private theorem agree_offset {d : ℕ} (hd : 0<d) (f g : Fin d→ℕ)
    (hf : ∀i, f i≤2) (hg : ∀i, g i≤2) (same : Nat.ModEq (modulus d) (value f) (value g)) :
    ∃ m : ℤ, ∀ i, (f i : ℤ)-(g i : ℤ)=m := by
  obtain ⟨f',mf,nf,cf,ef⟩ := stable_offset hd f hf
  obtain ⟨g',mg,ng,cg,eg⟩ := stable_offset hd g hg
  have eq := normalized_unique hd nf ng (cf.trans (same.trans cg.symm))
  refine ⟨(mf:ℤ)-mg,fun i => ?_⟩
  have := ef i
  have := eg i
  rw [eq] at *
  omega

private theorem bounded_bit {n : ℕ} (w : Word n) (i : ℕ) : bit w i≤1 := by
  unfold bit
  split
  next h => have := (w ⟨i,h⟩).isLt; omega
  next => decide

/-- If both classes of vertices along the path of overlapping pairs
    contain both binary digits, the residues identify a trace globally. -/
theorem unique_of_mixed {d : ℕ} (hd : 3≤d) (w v : Word (2*d+2)) (eq : code w=code v)
    (leftMix : ∃ a b, (a<d ∨ a=2*d+1) ∧ (b<d ∨ b=2*d+1) ∧ bit w a=0 ∧ bit w b=1)
    (midMix : ∃ a≤d, ∃ b≤d, bit w (d+a)=0 ∧ bit w (d+b)=1) : w=v := by
  let delta (i : ℕ) : ℤ := (bit w i:ℤ)-(bit v i:ℤ)
  have bound (i : ℕ) : -1≤delta i ∧ delta i≤1 := by
    dsimp [delta]; have := bounded_bit w i; have := bounded_bit v i; omega
  have shBound (u : Word (2*d+2)) (i : Fin d) : short u i≤2 := by
    unfold short; have := bounded_bit u i; have := bounded_bit u (d+i); omega
  have lgBound (u : Word (2*d+2)) (i : Fin (d+1)) : long u i≤2 := by
    unfold long; have := bounded_bit u i; have := bounded_bit u (d+1+i); omega
  obtain ⟨m,sh⟩ := agree_offset (by omega : 0<d) (short w) (short v) (shBound w) (shBound v)
    (show Nat.ModEq _ _ _ from congrArg Prod.fst eq)
  obtain ⟨n,lg⟩ := agree_offset (by omega : 0<d+1) (long w) (long v) (lgBound w) (lgBound v)
    (show Nat.ModEq _ _ _ from congrArg Prod.snd eq)
  have s (i : ℕ) (h : i<d) : delta i+delta (d+i)=m := by
    have p := sh ⟨i,h⟩
    simp only [short,Nat.cast_add] at p
    dsimp [delta]; omega
  have l (i : ℕ) (h : i≤d) : delta i+delta (d+1+i)=n := by
    have p := lg ⟨i,by omega⟩
    simp only [long,Nat.cast_add] at p
    dsimp [delta]; omega
  have step (i : ℕ) (h : i<d) : delta (d+(i+1))-delta (d+i)=n-m := by
    have a := s i h
    have b := l i h.le
    rw [show d+1+i=d+(i+1) by omega] at b
    omega
  have flat : m=n := by
    have a := step 0 (by omega)
    have b := step 1 (by omega)
    have c := step 2 (by omega)
    change delta (d+1)-delta (d+0)=n-m at a
    change delta (d+2)-delta (d+1)=n-m at b
    change delta (d+3)-delta (d+2)=n-m at c
    simp only [Nat.add_zero] at a
    have := bound d
    have := bound (d+3)
    omega
  have center (i : ℕ) (hi : i≤d) : delta (d+i)=delta d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i (by omega)
      have := ih (by omega)
      omega
  obtain ⟨a,ha,b,hb,az,bo⟩ := midMix
  have midZero : delta d=0 := by
    have ca := center a ha
    have cb := center b hb
    have bound := bounded_bit v (d+b)
    dsimp [delta] at ca cb ⊢
    omega
  have left (i : ℕ) (hi : i<d) : delta i=m := by
    have := s i hi
    have := center i hi.le
    omega
  have tail : delta (2*d+1)=m := by
    have p := l d le_rfl
    rw [show d+1+d=2*d+1 by omega] at p
    omega
  have outer (i : ℕ) (hi : i<d ∨ i=2*d+1) : delta i=m := hi.elim (left i) (fun e => e ▸ tail)
  obtain ⟨a,b,ha,hb,az,bo⟩ := leftMix
  have mzero : m=0 := by
    have ca := outer a ha
    have cb := outer b hb
    have bound := bounded_bit v b
    dsimp [delta] at ca cb
    omega
  funext i
  have h : delta i=0 := by
    have inside := i.isLt
    by_cases sm : i.val<d
    · rw [left i sm,mzero]
    by_cases last : i.val=2*d+1
    · have p := l d le_rfl
      rw [show d+1+d=2*d+1 by omega] at p
      rw [last]; omega
    · have e : d+(i.val-d)=i.val := by omega
      simpa only [e,midZero] using center (i.val-d) (by omega)
  apply Fin.ext
  simp [delta,bit,i.isLt] at h
  omega

private theorem even_scale (s r : ℕ) (hp : ∀ i<r, height (s+i) 8%2=0) :
    2^r*height (s+r) 8=3^r*height s 8 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have previous := ih (fun i hi => hp i (by omega))
    have h := hp r (by omega)
    have step : 2*height (s+r+1) 8=3*height (s+r) 8 := by rw [height]; omega
    calc 2^(r+1)*height (s+(r+1)) 8=2^r*(2*height (s+r+1) 8) := by rw [pow_succ]; ring
         _ = 3*(2^r*height (s+r) 8) := by rw [step]; ring
         _ = 3^(r+1)*height s 8 := by rw [previous,pow_succ]; ring

private theorem ratio {d : ℕ} (hd : 5≤d) : 8*3^d<2^d*2^(d+1) := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [show 2^(d+1+1)=2^(d+1)*2 by rw [pow_succ],pow_succ (2:ℕ) d,pow_succ (3:ℕ) d] at *
    ring_nf at ih ⊢
    omega

theorem middle_mixed {d : ℕ} (hd : 5≤d) :
    (∃ a≤d, digit (d+a)=0) ∧ ∃ b≤d, digit (d+b)=1 := by
  constructor
  · by_contra! all
    have even (i : ℕ) (hi : i<d+1) : height (d+i) 8%2=0 := by
      have p := all i (by omega)
      unfold digit at p
      by_contra ne
      simp [ne] at p
    have p := even_scale d (d+1) even
    have cop : Nat.Coprime (2^(d+1)) (3^(d+1)) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have dvd := cop.dvd_of_dvd_mul_left (show 2^(d+1)∣3^(d+1)*height d 8 from ⟨_,p.symm⟩)
    have hh := height_floor d
    have le := Nat.mul_le_mul_left (2^d) (Nat.le_of_dvd (by omega : 0<height d 8) dvd)
    have := ratio hd
    omega
  · by_contra! all
    have odd (i : ℕ) (hi : i<d+1) : height (d+i) 8%2=1 := by
      have p := all i (by omega)
      unfold digit at p
      by_cases z : height (d+i) 8%2=0
      · simp [z] at p
      · omega
    have := odd_run_bound d (d+1) odd
    omega

/-- For every half-length at least three, the two modular checksums
    identify the full parity prefix of seed 8 among all binary words. -/
theorem seed_unique {d : ℕ} (hd : 3≤d) (v : Word (2*d+2))
    (same : code v=orbitPair 0 d) : v=actual 0 d := by
  apply Eq.symm
  apply unique_of_mixed (by omega) _ v ((code_actual 0 d).trans same.symm)
  · by_cases small : d=3
    · subst d; exact ⟨7,0,Or.inr rfl,Or.inl (by decide),by decide,by decide⟩
    · refine ⟨3,0,Or.inl (by omega),Or.inl (by omega),?_,?_⟩ <;> rw [bit_actual (by omega)] <;> decide
  · by_cases small : d<5
    · interval_cases d
      · exact ⟨0,by decide,1,by decide,by decide,by decide⟩
      · exact ⟨3,by decide,0,by decide,by decide,by decide⟩
    obtain ⟨⟨a,ha,az⟩,b,hb,bo⟩ := middle_mixed (by omega : 5≤d)
    refine ⟨a,ha,b,hb,?_,?_⟩
    · simpa only [bit_actual (by omega : d+a<2*d+2),Nat.zero_add] using az
    · simpa only [bit_actual (by omega : d+b<2*d+2),Nat.zero_add] using bo

/-- The joint low-weight residue test is exact at every threshold for the seed. -/
theorem candidates_iff {d t k : ℕ} (hd : 3≤d) (hk : k≤2*d+2) :
    orbitPair 0 d∈candidates 0 d t k ↔ evens (2*d+2)≤t := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    have same := seed_unique hd v eq
    have low := (mem_filter.mp (mem_filter.mp hv).1).2
    rw [same] at low
    have ew := actual_weight 0 d
    simp only [Nat.zero_add,show evens 0=0 from rfl] at ew
    omega
  · intro h
    exact low_mem hk (by simpa only [Nat.zero_add,show evens 0=0 from rfl] using h)

/-- The global uniqueness threshold is sharp at half-length two. -/
theorem collision_two : ∃ v : Word 6, code (d:=2) v=orbitPair 0 2 ∧ v≠actual 0 2 := by
  let v : Word 6 := ![0,0,1,0,1,0]
  refine ⟨v,by decide,?_⟩
  intro eq
  have h := congrFun eq 0
  exact (by decide : v 0≠actual 0 2 0) h

#print axioms seed_unique
#print axioms candidates_iff
#print axioms collision_two

end Antihydra.AcceleratedNeighborUnique
