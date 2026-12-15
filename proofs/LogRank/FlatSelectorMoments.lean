import proofs.LogRank.CrossedCubeProtocol

/-! Alice selects which player supplies the address of a sign lookup. The
uniform row and column means vanish, all nonzero singular values are
equal, and both quadratic evaluation ranks grow quadratically in the
ordinary rank. The selector yields a logarithmic deterministic protocol. -/

namespace LogRank.FlatSelectorMoments

open Matrix Finset CubeMomentSharpness BilinearSignDimension
noncomputable section

abbrev Input (I : Type*) := Bool × I × (I → Bool)

def table (I : Type*) : Matrix (Input I) (Input I) ℝ := fun x y ↦
  if x.1 then sign y.1 * sign (x.2.2 y.2.1)
  else sign (x.2.2 x.2.1) * sign (y.2.2 x.2.1)

private theorem unitSign (b : Bool) : (sign b)^2=1 := by cases b <;> norm_num [sign]

theorem signs (I : Type*) (x y : Input I) : (table I x y)^2=1 := by
  unfold table
  split <;> rw [mul_pow,unitSign,unitSign,mul_one]

variable {I : Type*} [Fintype I] [DecidableEq I]

private def left (I : Type*) [DecidableEq I] : Matrix (Input I) (I⊕I) ℝ := fun x a ↦ match a with
  | .inl j => if x.1 then sign (x.2.2 j) else 0
  | .inr j => if !x.1 && decide (x.2.1=j) then sign (x.2.2 j) else 0

private def right (I : Type*) [DecidableEq I] : Matrix (I⊕I) (Input I) ℝ := fun a y ↦ match a with
  | .inl j => if j=y.2.1 then sign y.1 else 0
  | .inr j => sign (y.2.2 j)

private theorem factors :
    table I = (left I) * (right I) := by
  ext ⟨b,i,z⟩ ⟨c,j,w⟩
  cases b <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,table,left,right,
    mul_ite,ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,mul_comm]

theorem rank_le : (table I).rank≤2*Fintype.card I := by
  rw [factors]
  have h := (Matrix.rank_mul_le_left (left I) (right I)).trans
    (Matrix.rank_le_card_width _)
  simpa [two_mul] using h

private theorem word_sum (S : Finset I) (h : S.Nonempty) :
    ∑ z : I→Bool, parity S z=0 := by
  classical
  let f (i : I) (b : Bool) := if i∈S then sign b else 1
  have rep (z : I→Bool) : parity S z=∏ i,f i (z i) := by
    simp [parity,f,←prod_filter]
  simp_rw [rep]
  rw [←Fintype.prod_sum]
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [f,hi,Fintype.sum_bool,sign])

private theorem bit_sum (i : I) : ∑ z : I→Bool,sign (z i)=0 := by
  simpa [parity] using word_sum ({i}:Finset I) (singleton_nonempty i)

private theorem bit_dot (i j : I) :
    ∑ z : I→Bool,sign (z i)*sign (z j) =
      if i=j then (Fintype.card (I→Bool):ℝ) else 0 := by
  by_cases h : i=j
  · subst j
    simp [←sq,unitSign]
  · simpa [parity,h,Finset.prod_insert,sign] using word_sum ({i,j}:Finset I) (insert_nonempty _ _)

private abbrev dim (I : Type*) [Fintype I] : ℝ := Fintype.card I
private abbrev words (I : Type*) [Fintype I] : ℝ := 2^(Fintype.card I)

private def colWeights (I : Type*) [Fintype I] : I⊕I → ℝ
  | .inl _ => dim I*words I
  | .inr _ => words I

private def rowWeights (I : Type*) [Fintype I] : I⊕I → ℝ
  | .inl _ => 2*words I
  | .inr _ => 2*dim I*words I

private theorem gramL : (left I).transpose * left I = Matrix.diagonal (colWeights I) := by
  classical
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_cases h:i=j <;> simp [Matrix.mul_apply,Matrix.transpose_apply,left,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply,colWeights,bit_dot,h,smul_eq_mul,dim,words]
    | inr j => simp [Matrix.mul_apply,Matrix.transpose_apply,left,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply]
  | inr i =>
    cases b with
    | inl j => simp [Matrix.mul_apply,Matrix.transpose_apply,left,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply]
    | inr j =>
      by_cases h:i=j <;> simp [Matrix.mul_apply,Matrix.transpose_apply,left,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply,colWeights,ite_mul,mul_ite,bit_dot,h,dim,words]

private theorem gramR : right I * (right I).transpose = Matrix.diagonal (rowWeights I) := by
  classical
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_cases h:i=j <;> simp [Matrix.mul_apply,Matrix.transpose_apply,right,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply,rowWeights,ite_mul,mul_ite,sign,h,dim,words,two_mul]
    | inr j => simp [Matrix.mul_apply,Matrix.transpose_apply,right,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply,ite_mul,bit_sum,←Finset.mul_sum]
  | inr i =>
    cases b with
    | inl j => simp [Matrix.mul_apply,Matrix.transpose_apply,right,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply,mul_ite,bit_sum,←Finset.sum_mul]
    | inr j =>
      by_cases h:i=j <;> simp [Matrix.mul_apply,Matrix.transpose_apply,right,Fintype.sum_prod_type,
        Fintype.sum_bool,Matrix.diagonal_apply,rowWeights,bit_dot,h,dim,words,two_mul]
      all_goals ring

/-- All nonzero singular values are equal: the indicated constant is
their common square before normalization by the two input cardinalities. -/
theorem flat : table I * (table I).transpose * table I =
    (2*(Fintype.card I:ℝ)*((2:ℝ)^(Fintype.card I))^2) • table I := by
  rw [factors,Matrix.transpose_mul]
  have g : ((left I*right I)*((right I).transpose*(left I).transpose))*(left I*right I) =
      left I * ((right I*(right I).transpose)*((left I).transpose*left I)) * right I := by
    simp only [Matrix.mul_assoc]
  rw [g,gramL,gramR,Matrix.diagonal_mul_diagonal]
  have c : (fun j ↦ rowWeights I j*colWeights I j) = fun _ ↦ 2*dim I*(words I)^2 := by
    funext j
    cases j <;> simp [rowWeights,colWeights] <;> ring
  rw [c,←Matrix.smul_one_eq_diagonal,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

theorem rank_eq (n : ℕ) (hn : 0<n) : (table (Fin n)).rank=2*n := by
  classical
  let P := left (Fin n)
  let Q := right (Fin n)
  let d := fun j ↦ colWeights (Fin n) j * rowWeights (Fin n) j
  have g : P.transpose * table (Fin n) * Q.transpose = Matrix.diagonal d := by
    rw [factors]
    change P.transpose * (P*Q) * Q.transpose = _
    calc
      _ = (P.transpose*P)*(Q*Q.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show P.transpose*P = _ from gramL,show Q*Q.transpose = _ from gramR,
                        Matrix.diagonal_mul_diagonal]
  have le := (Matrix.rank_mul_le_left (P.transpose*table (Fin n)) Q.transpose).trans
    (Matrix.rank_mul_le_right P.transpose (table (Fin n)))
  rw [g,Matrix.rank_diagonal] at le
  have nz (j : Fin n⊕Fin n) : d j≠0 := by
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
    cases j <;> simp [d,colWeights,rowWeights,dim,words,hn.ne']
  have equiv : {j // d j≠0} ≃ (Fin n⊕Fin n) :=
    ⟨Subtype.val,fun j ↦ ⟨j,nz j⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [Fintype.card_congr equiv] at le
  exact le_antisymm (by simpa using (rank_le (I:=Fin n))) (by simpa [two_mul] using le)

theorem balanced_rows (x : Input I) : ∑ y,table I x y=0 := by
  obtain ⟨b,i,z⟩ := x
  cases b
  · simp [table,Fintype.sum_prod_type,Fintype.sum_bool,←Finset.mul_sum,bit_sum]
  · simp [table,Fintype.sum_prod_type,Fintype.sum_bool,show sign true= -1 by rfl,
      show sign false=1 by rfl,Finset.sum_neg_distrib]

theorem balanced_cols (y : Input I) : ∑ x,table I x y=0 := by
  obtain ⟨b,j,w⟩ := y
  simp [table,Fintype.sum_prod_type,Fintype.sum_bool,←Finset.mul_sum,←Finset.sum_mul,bit_sum]

private theorem moment_sub {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (f : A→X) (g : B→Y) :
    (moments (M.submatrix f g)).rank≤(moments M).rank :=
  IntegerRankReduction.submatrix_le (moments M) (fun ij : A×A ↦ (f ij.1,f ij.2)) g

/-- Both orientations contain a full coordinate cube as an actual submatrix. -/
theorem lower (n : ℕ) (hn : 0<n) :
    1+n.choose 2≤(moments (table (Fin n))).rank ∧
    1+n.choose 2≤(moments (table (Fin n)).transpose).rank := by
  let i₀ : Fin n := ⟨0,hn⟩
  let row (i : Fin n) : Input (Fin n) := (false,i,fun _ ↦ false)
  let word (z : Fin n→Bool) : Input (Fin n) := (false,i₀,z)
  let col (i : Fin n) : Input (Fin n) := (false,i,fun _ ↦ false)
  let word' (z : Fin n→Bool) : Input (Fin n) := (true,i₀,z)
  have a : (table (Fin n)).submatrix row word = cube (Fin n) := by
    ext i z
    simp [row,word,Matrix.submatrix,table,cube,sign]
  have b : (table (Fin n)).transpose.submatrix col word' = cube (Fin n) := by
    ext i z
    simp [col,word',Matrix.submatrix,Matrix.transpose,table,cube,sign]
  have m := (CubeMomentSharpness.sharpness n hn).2.2
  exact ⟨m.symm.trans_le (a ▸ moment_sub (table (Fin n)) row word),
    m.symm.trans_le (b ▸ moment_sub (table (Fin n)).transpose col word')⟩

open XorCoverProtocol UniversalCompletion MultiplicativeFoldProtocol

omit [DecidableEq I] in
/-- Alice announces the selector. The party holding the address names it,
then the two relevant sign bits determine the output. -/
theorem protocol (d : ℕ) (space : Fintype.card I≤2^d) :
    ∃ p : Protocol (Input I) (Input I), p.cost≤d+3 ∧
      ∀ x y, phase ((p.eval x y : ℤ):Bit)=table I x y := by
  classical
  let send (i : I) (a : Bool) : Protocol (Input I) (Input I) :=
    .bob (fun y ↦ xor a (y.2.2 i)) (.leaf 1) (.leaf 0)
  let fromIndex (i : I) : Protocol (Input I) (Input I) :=
    .alice (fun x ↦ x.2.2 i) (send i true) (send i false)
  let reply (i : I) (a : Bool) : Protocol (Input I) (Input I) :=
    .bob (fun x ↦ xor a (x.2.2 i)) (.leaf 1) (.leaf 0)
  let fromWord (i : I) : Protocol (Input I) (Input I) :=
    .alice (fun y ↦ y.1) (reply i true) (reply i false)
  obtain ⟨p₀,h₀,e₀⟩ := announce d 2 space (fun x : Input I ↦ x.2.1) fromIndex
    (fun _ ↦ by simp [fromIndex,send,Protocol.cost])
  obtain ⟨p₁,h₁,e₁⟩ := announce d 2 space (fun y : Input I ↦ y.2.1) fromWord
    (fun _ ↦ by simp [fromWord,reply,Protocol.cost])
  refine ⟨.alice (fun x ↦ x.1) (ResidueProtocol.swap p₁) p₀,?_,?_⟩
  · simp [Protocol.cost,ResidueProtocol.swap_cost]
    omega
  · rintro ⟨b,i,z⟩ ⟨c,j,w⟩
    cases b
    · simp only [Protocol.eval,Bool.false_eq_true,if_false,e₀,table,fromIndex,send]
      cases a : z i <;> cases h : w i <;> simp [a,h,phase,sign,Protocol.eval]
    · simp only [Protocol.eval,if_true,ResidueProtocol.swap_eval,e₁,table,fromWord,reply]
      cases c <;> cases h : z j <;> simp [h,phase,sign,Protocol.eval]

end
end LogRank.FlatSelectorMoments
