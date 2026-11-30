import proofs.LucysMoonlight.MainPhaseAutomata
import proofs.LucysMoonlight.MainPhaseCertificate

/-! Core-only paired ternary encoding for future finite certificate checking.
No candidate invariant or claim about a Moonlight checkpoint is asserted. -/
namespace Autoproofs.LucysMoonlight.PairedTernary

abbrev Digit := Fin 3 × Fin 3
abbrev Word := List Digit

def zeroDigit : Digit := (0,0)

def decode : Word → Nat × Nat
  | [] => (0,0)
  | d :: ds => (d.1.val + 3*(decode ds).1, d.2.val + 3*(decode ds).2)

theorem exists_decode (a b : Nat) : ∃ word : Word, decode word = (a,b) := by
  have aux : ∀ n a b : Nat, a+b ≤ n → ∃ word : Word, decode word = (a,b) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hn
      by_cases hz : a = 0 ∧ b = 0
      · obtain ⟨rfl,rfl⟩ := hz
        exact ⟨[],rfl⟩
      · have hsmall : a/3+b/3 < n := by omega
        obtain ⟨word, hw⟩ := ih (a/3+b/3) hsmall (a/3) (b/3) (by omega)
        let digit : Digit := (⟨a%3, Nat.mod_lt a (by decide)⟩,
                               ⟨b%3, Nat.mod_lt b (by decide)⟩)
        refine ⟨digit::word, ?_⟩
        simp only [decode, hw, digit, Prod.mk.injEq]
        omega
  exact aux (a+b) a b (by omega)

theorem decode_append_zero (word : Word) : decode (word ++ [zeroDigit]) = decode word := by
  induction word with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, decode, ih]

def pad (word : Word) (k : Nat) : Word := word ++ List.replicate k zeroDigit

theorem decode_pad (word : Word) (k : Nat) : decode (pad word k) = decode word := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    have h : pad word (k+1) = pad word k ++ [zeroDigit] := by
      simp only [pad, List.replicate_succ', List.append_assoc]
    rw [h,decode_append_zero,ih]

theorem length_pad (word : Word) (k : Nat) : (pad word k).length = word.length+k := by
  simp [pad]

def run {Q : Type} (delta : Q → Digit → Q) : Q → Word → Q
  | q, [] => q
  | q, d::ds => run delta (delta q d) ds

theorem run_append {Q : Type} (delta : Q → Digit → Q)
    (q : Q) (u v : Word) : run delta q (u++v) = run delta (run delta q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons d ds ih => exact ih (delta q d)

theorem accept_append_zero {Q : Type} (delta : Q → Digit → Q) (accept : Q → Prop)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q)
    (q : Q) (word : Word) :
    accept (run delta q (word++[zeroDigit])) ↔ accept (run delta q word) := by
  rw [run_append]
  exact padding (run delta q word)

theorem accept_pad {Q : Type} (delta : Q → Digit → Q) (accept : Q → Prop)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q)
    (q : Q) (word : Word) (k : Nat) :
    accept (run delta q (pad word k)) ↔ accept (run delta q word) := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    have h : pad word (k+1) = pad word k ++ [zeroDigit] := by
      simp only [pad, List.replicate_succ', List.append_assoc]
    rw [h,accept_append_zero delta accept padding,ih]

/-- Two number words can always be extended to a common finite length. -/
theorem aligned_padding (u v : Word) :
    ∃ u' v' : Word, u'.length = v'.length ∧
      decode u' = decode u ∧ decode v' = decode v ∧
      (∀ {Q : Type} (delta : Q → Digit → Q) (accept : Q → Prop)
        (_padding : ∀ q, accept (delta q zeroDigit) ↔ accept q) (q : Q),
        (accept (run delta q u') ↔ accept (run delta q u)) ∧
        (accept (run delta q v') ↔ accept (run delta q v))) := by
  refine ⟨pad u v.length, pad v u.length, ?_, decode_pad _ _, decode_pad _ _, ?_⟩
  · simp only [length_pad]
    omega
  · intro Q delta accept padding q
    exact ⟨accept_pad delta accept padding q u v.length,
      accept_pad delta accept padding q v u.length⟩

/-- Numeric acceptance means some (possibly zero-padded) word is accepted. -/
def Numeric {Q : Type} (delta : Q → Digit → Q) (accept : Q → Prop) (q0 : Q)
    (a b : Nat) : Prop := ∃ word : Word, decode word = (a,b) ∧ accept (run delta q0 word)

/-- Universal equal-length word preservation suffices for numeric closure.
The successor representation is obtained constructively, then both words are
padded. No bound on the successor's digit length is assumed. -/
theorem numeric_preservation {Q : Type} (delta : Q → Digit → Q) (accept : Q → Prop)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q) (q0 : Q)
    (relation : (Nat × Nat) → (Nat × Nat) → Prop)
    (preserve : ∀ u v : Word, u.length = v.length → relation (decode u) (decode v) →
      accept (run delta q0 u) → accept (run delta q0 v))
    (a b c d : Nat) (hrel : relation (a,b) (c,d))
    (hi : Numeric delta accept q0 a b) : Numeric delta accept q0 c d := by
  obtain ⟨u,hu,hi⟩ := hi
  obtain ⟨v,hv⟩ := exists_decode c d
  obtain ⟨u',v',hlen,hdu,hdv,hpad⟩ := aligned_padding u v
  have hacc := ((hpad delta accept padding q0).1).mpr hi
  have hrel' : relation (decode u') (decode v') := by rw [hdu,hdv,hu,hv]; exact hrel
  have hout := preserve u' v' hlen hrel' hacc
  exact ⟨v',by rw [hdv,hv],hout⟩

abbrev JointDigit := Digit × Digit

theorem zip_fst (u v : Word) (hlen : u.length = v.length) :
    (u.zip v).map Prod.fst = u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons e es => simp at hlen
  | cons d ds ih =>
    cases v with
    | nil => simp at hlen
    | cons e es =>
      change d :: (ds.zip es).map Prod.fst = d :: ds
      rw [ih es (by simpa using hlen)]

theorem zip_snd (u v : Word) (hlen : u.length = v.length) :
    (u.zip v).map Prod.snd = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons e es => simp at hlen
  | cons d ds ih =>
    cases v with
    | nil => simp at hlen
    | cons e es =>
      change e :: (ds.zip es).map Prod.snd = e :: es
      rw [ih es (by simpa using hlen)]

def toFour (d : JointDigit) : MainPhaseAutomata.Four :=
  ⟨(d.1.1.val : Int), (d.1.2.val : Int), (d.2.1.val : Int), (d.2.2.val : Int)⟩

/-- The four signed linear-equation coordinates are the casts of the two
natural pairs decoded from the input/output projections. -/
theorem decode_joint (word : List JointDigit) :
    MainPhaseAutomata.decodeFour (word.map toFour) =
      ⟨((decode (word.map Prod.fst)).1 : Int),
       ((decode (word.map Prod.fst)).2 : Int),
       ((decode (word.map Prod.snd)).1 : Int),
       ((decode (word.map Prod.snd)).2 : Int)⟩ := by
  induction word with
  | nil => rfl
  | cons d ds ih =>
    simp [MainPhaseAutomata.decodeFour, toFour, decode, ih]

theorem dfaRun_fst {Q : Type} (delta : Q → Digit → Q)
    (q : Q) (word : List JointDigit) :
    MainPhaseAutomata.dfaRun (fun q d => delta q d.1) q word =
      run delta q (word.map Prod.fst) := by
  induction word generalizing q with
  | nil => rfl
  | cons d ds ih => exact ih (delta q d.1)

theorem dfaRun_snd {Q : Type} (delta : Q → Digit → Q)
    (q : Q) (word : List JointDigit) :
    MainPhaseAutomata.dfaRun (fun q d => delta q d.2) q word =
      run delta q (word.map Prod.snd) := by
  induction word generalizing q with
  | nil => rfl
  | cons d ds ih => exact ih (delta q d.2)

/-- Adapter for the single 81-symbol alphabet of the checked carry/product
theorem: equal-length input and output words are zipped, and arbitrary numeric
successors are represented and padded before the word theorem is applied. -/
theorem joint_numeric_preservation {Q : Type}
    (delta : Q → Digit → Q) (accept : Q → Prop)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q) (q0 : Q)
    (relation : (Nat × Nat) → (Nat × Nat) → Prop)
    (preserve : ∀ word : List JointDigit,
      relation (decode (word.map Prod.fst)) (decode (word.map Prod.snd)) →
      accept (MainPhaseAutomata.dfaRun (fun q d => delta q d.1) q0 word) →
      accept (MainPhaseAutomata.dfaRun (fun q d => delta q d.2) q0 word))
    (a b c d : Nat) (hrel : relation (a,b) (c,d))
    (hi : Numeric delta accept q0 a b) : Numeric delta accept q0 c d := by
  apply numeric_preservation delta accept padding q0 relation ?_ a b c d hrel hi
  intro u v hlen huv hu
  have hp := preserve (u.zip v)
  rw [dfaRun_fst,dfaRun_snd,zip_fst u v hlen,zip_snd u v hlen] at hp
  exact hp huv hu

/-- This characterizes every representation of first counter zero, including
the empty word and all noncanonical zero-padded words. -/
theorem decode_first_zero_iff (word : Word) :
    (decode word).1 = 0 ↔ ∀ d, d ∈ word → d.1.val = 0 := by
  induction word with
  | nil => simp [decode]
  | cons d ds ih =>
    constructor
    · intro hz
      change d.1.val + 3*(decode ds).1 = 0 at hz
      have hd : d.1.val = 0 := by omega
      have ht : (decode ds).1 = 0 := by omega
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact ih.mp ht e he
    · intro hz
      have hd := hz d (by simp)
      have ht : (decode ds).1 = 0 := ih.mpr (by
        intro e he
        exact hz e (by simp [he]))
      change d.1.val + 3*(decode ds).1 = 0
      omega

def resetDigit : Digit := (1,2)

/-- Every word for the reset boundary starts with `(1,2)` and then has zero
first-coordinate digits. No choice of a canonical representation is used. -/
theorem decode_reset_shape (word : Word)
    (ha : (decode word).1 = 1) (hb : (decode word).2 % 3 = 2) :
    ∃ tail : Word, word = resetDigit :: tail ∧ ∀ d, d ∈ tail → d.1.val = 0 := by
  cases word with
  | nil => simp [decode] at ha
  | cons digit tail =>
    have hda := digit.1.isLt
    have hdb := digit.2.isLt
    change digit.1.val + 3*(decode tail).1 = 1 at ha
    change (digit.2.val + 3*(decode tail).2) % 3 = 2 at hb
    have haDigit : digit.1.val = 1 := by omega
    have hbDigit : digit.2.val = 2 := by omega
    have htail : (decode tail).1 = 0 := by omega
    have hd : digit = resetDigit := by
      apply Prod.ext
      · exact Fin.ext haDigit
      · exact Fin.ext hbDigit
    refine ⟨tail, by rw [hd], (decode_first_zero_iff tail).mp htail⟩

/-- A subset closed under all `(0,db)` letters contains the run of every word
whose first-coordinate digits are zero. -/
theorem run_zero_first_mem {Q : Type} (delta : Q → Digit → Q) (S : Q → Prop)
    (closed : ∀ q d, S q → d.1.val = 0 → S (delta q d))
    (q : Q) (word : Word) (hq : S q)
    (hword : ∀ d, d ∈ word → d.1.val = 0) : S (run delta q word) := by
  induction word generalizing q with
  | nil => exact hq
  | cons d ds ih =>
    have hd := hword d (by simp)
    apply ih (delta q d) (closed q d hq hd)
    intro e he
    exact hword e (by simp [he])

theorem zero_language_rejected {Q : Type}
    (delta : Q → Digit → Q) (accept S : Q → Prop) (q0 : Q)
    (initial : S q0)
    (closed : ∀ q d, S q → d.1.val = 0 → S (delta q d))
    (reject : ∀ q, S q → ¬ accept q)
    (word : Word) (hz : (decode word).1 = 0) : ¬ accept (run delta q0 word) := by
  exact reject _ (run_zero_first_mem delta S closed q0 word initial
    ((decode_first_zero_iff word).mp hz))

theorem reset_language_rejected {Q : Type}
    (delta : Q → Digit → Q) (accept S : Q → Prop) (q0 : Q)
    (initial : S (delta q0 resetDigit))
    (closed : ∀ q d, S q → d.1.val = 0 → S (delta q d))
    (reject : ∀ q, S q → ¬ accept q)
    (word : Word) (ha : (decode word).1 = 1) (hb : (decode word).2 % 3 = 2) :
    ¬ accept (run delta q0 word) := by
  obtain ⟨tail,rfl,ht⟩ := decode_reset_shape word ha hb
  exact reject _ (run_zero_first_mem delta S closed (delta q0 resetDigit) tail initial ht)

/-- Explicit finite-table obligations can now supply the numeric certificate:
two closed rejecting subsets handle every representation of both forbidden
boundaries, and universal main-word preservation supplies numeric closure.
No actual DFA, rejecting subsets, carry tables, or target member is asserted. -/
theorem numeric_main_phase_certificate {Q : Type}
    (delta : Q → Digit → Q) (accept : Q → Prop) (q0 : Q)
    (padding : ∀ q, accept (delta q zeroDigit) ↔ accept q)
    (zeroStates resetStates : Q → Prop)
    (zeroInitial : zeroStates q0)
    (zeroClosed : ∀ q d, zeroStates q → d.1.val = 0 → zeroStates (delta q d))
    (zeroReject : ∀ q, zeroStates q → ¬ accept q)
    (resetInitial : resetStates (delta q0 resetDigit))
    (resetClosed : ∀ q d, resetStates q → d.1.val = 0 → resetStates (delta q d))
    (resetReject : ∀ q, resetStates q → ¬ accept q)
    (mainWords : ∀ word : List JointDigit,
      MainRelation (decode (word.map Prod.fst)) (decode (word.map Prod.snd)) →
      accept (MainPhaseAutomata.dfaRun (fun q d => delta q d.1) q0 word) →
      accept (MainPhaseAutomata.dfaRun (fun q d => delta q d.2) q0 word)) :
    MainPhaseCertificate (Numeric delta accept q0) := by
  constructor
  · intro b hi
    obtain ⟨word,hw,ha⟩ := hi
    have hz : (decode word).1 = 0 := by rw [hw]
    exact zero_language_rejected delta accept zeroStates q0 zeroInitial
      zeroClosed zeroReject word hz ha
  · intro b hb hi
    obtain ⟨word,hw,ha⟩ := hi
    have h1 : (decode word).1 = 1 := by rw [hw]
    have h2 : (decode word).2 % 3 = 2 := by rw [hw]; exact hb
    exact reset_language_rejected delta accept resetStates q0 resetInitial
      resetClosed resetReject word h1 h2 ha
  · intro a b hfund hi
    exact joint_numeric_preservation delta accept padding q0 MainRelation mainWords
      a b (a-mainCost b) (mainStep b)
      ((main_relation_iff _ _ _ _).mpr ⟨hfund,rfl,rfl⟩) hi

end Autoproofs.LucysMoonlight.PairedTernary
