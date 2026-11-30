import proofs.LucysMoonlight.PairedTernary

/-! Kernel-checked pumping for paired ternary automata with at most four
states. This file proves a finite necessary acceptance condition; it does
not assert that the giant checkpoint halts or resets. -/

namespace Autoproofs.LucysMoonlight.PairedTernary

private theorem shorten_four {n : Nat} (hn : n ≤ 4)
    (delta : Fin n → Digit → Fin n) (q : Fin n)
    (a b c d : Digit) (S : Digit → Prop)
    (ha : S a) (hb : S b) (hc : S c) (hd : S d) :
    ∃ v : Word, v.length ≤ 3 ∧ (∀ e, e ∈ v → S e) ∧
      run delta q v = run delta q [a,b,c,d] := by
  let q1 := delta q a
  let q2 := delta q1 b
  let q3 := delta q2 c
  let q4 := delta q3 d
  by_cases h01 : q = q1
  · refine ⟨[b,c,d], by simp, by simp_all, ?_⟩
    exact congrArg (fun s => run delta s [b,c,d]) h01
  by_cases h02 : q = q2
  · refine ⟨[c,d], by simp, by simp_all, ?_⟩
    exact congrArg (fun s => run delta s [c,d]) h02
  by_cases h03 : q = q3
  · refine ⟨[d], by simp, by simp_all, ?_⟩
    exact congrArg (fun s => run delta s [d]) h03
  by_cases h04 : q = q4
  · exact ⟨[], by simp, by simp, h04⟩
  by_cases h12 : q1 = q2
  · refine ⟨[a,c,d], by simp, by simp_all, ?_⟩
    exact congrArg (fun s => run delta s [c,d]) h12
  by_cases h13 : q1 = q3
  · refine ⟨[a,d], by simp, by simp_all, ?_⟩
    exact congrArg (fun s => run delta s [d]) h13
  by_cases h14 : q1 = q4
  · exact ⟨[a], by simp, by simp_all, h14⟩
  by_cases h23 : q2 = q3
  · refine ⟨[a,b,d], by simp, by simp_all, ?_⟩
    exact congrArg (fun s => run delta s [d]) h23
  by_cases h24 : q2 = q4
  · exact ⟨[a,b], by simp, by simp_all, h24⟩
  by_cases h34 : q3 = q4
  · exact ⟨[a,b,c], by simp, by simp_all, h34⟩
  have h0 := q.isLt
  have h1 := q1.isLt
  have h2 := q2.isLt
  have h3 := q3.isLt
  have h4 := q4.isLt
  simp only [Fin.ext_iff] at h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  omega

/-- Every path in an automaton with at most four states has a path of at
most three letters to the same endpoint, using only the allowed alphabet. -/
theorem four_state_short_path {n : Nat} (hn : n ≤ 4)
    (delta : Fin n → Digit → Fin n) (q : Fin n)
    (S : Digit → Prop) (word : Word) (hS : ∀ e, e ∈ word → S e) :
    ∃ v : Word, v.length ≤ 3 ∧ (∀ e, e ∈ v → S e) ∧
      run delta q v = run delta q word := by
  have aux : ∀ N, ∀ word : Word, word.length ≤ N →
      (∀ e, e ∈ word → S e) →
      ∃ v : Word, v.length ≤ 3 ∧ (∀ e, e ∈ v → S e) ∧
        run delta q v = run delta q word := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro word hN hw
      by_cases hshort : word.length ≤ 3
      · exact ⟨word, hshort, hw, rfl⟩
      cases word with
      | nil => simp at hshort
      | cons a rest =>
        cases rest with
        | nil => simp at hshort
        | cons b rest =>
          cases rest with
          | nil => simp at hshort
          | cons c rest =>
            cases rest with
            | nil => simp at hshort
            | cons d rest =>
              obtain ⟨v, hvlen, hvS, hvq⟩ := shorten_four hn delta q a b c d S
                (hw a (by simp)) (hw b (by simp)) (hw c (by simp)) (hw d (by simp))
              have hlen : (v++rest).length < N := by
                simp only [List.length_append, List.length_cons] at *
                omega
              have hletters : ∀ e, e ∈ v++rest → S e := by
                intro e he
                rcases List.mem_append.mp he with he | he
                · exact hvS e he
                · exact hw e (by simp [he])
              obtain ⟨v', hv'len, hv'S, hv'q⟩ :=
                ih (v++rest).length hlen (v++rest) (by omega) hletters
              refine ⟨v', hv'len, hv'S, ?_⟩
              calc
                run delta q v' = run delta q (v++rest) := hv'q
                _ = run delta q ([a,b,c,d]++rest) := by
                  rw [run_append, run_append, hvq]
                _ = run delta q (a::b::c::d::rest) := rfl
  exact aux word.length word (by omega) hS


theorem decode_append (u v : Word) :
    decode (u++v) =
      ((decode u).1 + 3^u.length*(decode v).1,
       (decode u).2 + 3^u.length*(decode v).2) := by
  induction u with
  | nil => simp [decode]
  | cons d ds ih =>
    simp only [List.cons_append, decode, ih, List.length_cons, Nat.pow_succ]
    apply Prod.ext <;>
      simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

theorem decode_bounds (word : Word) :
    (decode word).1 < 3^word.length ∧ (decode word).2 < 3^word.length := by
  induction word with
  | nil => simp [decode]
  | cons d ds ih =>
    have h1 := d.1.isLt
    have h2 := d.2.isLt
    simp only [decode, List.length_cons, Nat.pow_succ]
    omega

theorem decode_second_zero_iff (word : Word) :
    (decode word).2 = 0 ↔ ∀ d, d ∈ word → d.2.val = 0 := by
  induction word with
  | nil => simp [decode]
  | cons d ds ih =>
    constructor
    · intro hz
      change d.2.val + 3*(decode ds).2 = 0 at hz
      have hd : d.2.val = 0 := by omega
      have ht : (decode ds).2 = 0 := by omega
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact ih.mp ht e he
    · intro hz
      have hd := hz d (by simp)
      have ht : (decode ds).2 = 0 := ih.mpr (by
        intro e he
        exact hz e (by simp [he]))
      change d.2.val + 3*(decode ds).2 = 0
      omega

/-- With four states, an accepted checkpoint with the selected eight low
ternary digits forces an accepted checkpoint among the 27 short completions.
The theorem concerns numeric acceptance of arbitrary padded words. -/
theorem four_state_numeric_completion {n : Nat} (hn : n ≤ 4)
    (delta : Fin n → Digit → Fin n) (accept : Fin n → Prop) (q0 : Fin n)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q)
    (A : Nat) (hA : A % 6561 = 3906)
    (hi : Numeric delta accept q0 A 8) :
    ∃ q : Nat, q < 27 ∧ Numeric delta accept q0 (3906+6561*q) 8 := by
  obtain ⟨word, hword, hacc⟩ := hi
  let w := pad word 8
  have hw : decode w = (A,8) := by
    change decode (pad word 8) = (A,8)
    rw [decode_pad]
    exact hword
  have hwa : accept (run delta q0 w) := (accept_pad delta accept padding q0 word 8).mpr hacc
  have hwlen : 8 ≤ w.length := by simp [w, length_pad]
  let u := w.take 8
  let v := w.drop 8
  have huv : u++v = w := List.take_append_drop 8 w
  have hulen : u.length = 8 := by simp [u, List.length_take, Nat.min_eq_left hwlen]
  have hdecode :
      ((decode u).1+6561*(decode v).1,
       (decode u).2+6561*(decode v).2) = (A,8) := by
    have hh : decode (u++v) = (A,8) := by rw [huv]; exact hw
    rw [decode_append, hulen] at hh
    exact hh
  have hdu := decode_bounds u
  rw [hulen] at hdu
  have hu1 : (decode u).1 = 3906 := by
    have hh := congrArg Prod.fst hdecode
    simp only [Prod.fst] at hh
    have hpow : (3:Nat)^8 = 6561 := by decide
    rw [hpow] at hdu
    omega
  have hu2 : (decode u).2 = 8 := by
    have hh := congrArg Prod.snd hdecode
    simp only [Prod.snd] at hh
    omega
  have hv2 : (decode v).2 = 0 := by
    have hh := congrArg Prod.snd hdecode
    simp only [Prod.snd] at hh
    omega
  obtain ⟨v', hvlen, hvS, hvrun⟩ := four_state_short_path hn delta (run delta q0 u)
    (fun d => d.2.val = 0) v ((decode_second_zero_iff v).mp hv2)
  have hv'2 : (decode v').2 = 0 := (decode_second_zero_iff v').mpr hvS
  have hq : (decode v').1 < 27 := by
    have hb := (decode_bounds v').1
    have hp := Nat.pow_le_pow_right (show 0 < 3 by decide) hvlen
    have hpow : (3:Nat)^3 = 27 := by decide
    rw [hpow] at hp
    omega
  refine ⟨(decode v').1, hq, u++v', ?_, ?_⟩
  · rw [decode_append, hulen, hu1, hu2, hv'2]
  · rw [run_append, hvrun, ←run_append, huv]
    exact hwa

/-- The certified giant checkpoint has the low ternary prefix used above. -/
theorem checkpoint_low_eight : checkpointCounter % 6561 = 3906 := by decide +kernel

theorem four_state_checkpoint_completion {n : Nat} (hn : n ≤ 4)
    (delta : Fin n → Digit → Fin n) (accept : Fin n → Prop) (q0 : Fin n)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q)
    (hi : Numeric delta accept q0 checkpointCounter 8) :
    ∃ q : Nat, q < 27 ∧ Numeric delta accept q0 (3906+6561*q) 8 :=
  four_state_numeric_completion hn delta accept q0 padding checkpointCounter checkpoint_low_eight hi

/-- The pumping consequence can be combined with any independently proved
rejection of the 27 short completions. -/
theorem four_state_checkpoint_excluded {n : Nat} (hn : n ≤ 4)
    (delta : Fin n → Digit → Fin n) (accept : Fin n → Prop) (q0 : Fin n)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q)
    (reject : ∀ q : Nat, q < 27 → ¬ Numeric delta accept q0 (3906+6561*q) 8) :
    ¬ Numeric delta accept q0 checkpointCounter 8 := by
  intro hi
  obtain ⟨q,hq,ha⟩ := four_state_checkpoint_completion hn delta accept q0 padding hi
  exact reject q hq ha

end Autoproofs.LucysMoonlight.PairedTernary
