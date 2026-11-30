import Lean.Elab.Tactic.Omega

/-!
# Lucy's Moonlight: certified arithmetic progress

This file studies the published two-counter macro recurrence for
`1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`.

It does not formalize a Turing-machine interpreter or reprove the external
simulation theorem connecting the recurrence to the machine. In particular,
none of the theorems below asserts eventual halting or nonhalting.
-/

namespace Autoproofs.LucysMoonlight

/-- `none` is the absorbing halt state; `some (a,b)` is a live macro state. -/
abbrev State := Option (Nat × Nat)

/-- The published arithmetic transition, with natural-number division. -/
def step : State → State
  | none => none
  | some (a, b) =>
    if a = 0 then
      if b % 3 = 0 then some (2 * (b / 3), 8)
      else some (0, 8 * (b / 3) + 5)
    else if b % 3 = 0 then some (a - 1, 8 * (b / 3) + 6)
    else if a = 1 then
      if b % 3 = 1 then none
      else some (2 * (b / 3) + 4, 8)
    else if b % 3 = 1 then some (a - 2, 8 * (b / 3) + 16)
    else some (a - 2, 8 * (b / 3) + 22)

/-- Exactly `n` macro transitions, with halt absorbing. -/
def run : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    match step s with
    | none => none
    | some (a, b) => run n (some (a, b))

/-- This is the open arithmetic question, not a proved theorem. -/
def Halts : Prop := ∃ n, run n (some (0, 0)) = none

@[simp] theorem step_halt : step none = none := rfl

@[simp] theorem run_halt (n : Nat) : run n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rfl

/-- Composition of two finite prefixes. -/
theorem run_add (m n : Nat) (s : State) :
    run (m + n) s = run n (run m s) := by
  induction m generalizing s with
  | zero => simp only [Nat.zero_add, run]
  | succ m ih =>
    cases hs : step s with
    | none => simp only [Nat.succ_add, run, hs, run_halt]
    | some p =>
      cases p with
      | mk a b => simpa only [Nat.succ_add, run, hs] using ih (some (a, b))

/-- Precisely the published halting branch. -/
theorem step_eq_halt_iff (a b : Nat) :
    step (some (a, b)) = none ↔ a = 1 ∧ b % 3 = 1 := by
  simp only [step]
  repeat (first | split | simp_all)

/-- The first reset from the blank-tape macro start. -/
theorem checkpoint_zero : run 1 (some (0, 0)) = some (0, 8) := by decide

/-- The next reset has first counter 14. -/
theorem checkpoint_fourteen : run 3 (some (0, 0)) = some (14, 8) := by decide

/-- The next reset has first counter 11292. -/
theorem checkpoint_11292 : run 11 (some (0, 0)) = some (11292, 8) := by decide

/-- The exact first counter at the fourth reset checkpoint. -/
def checkpointCounter : Nat :=
  8282581182265963777660116067041084396825871729769475063015437507606888488657640984741410755868651202413557949100792150345468805096096950985621014344543514277244259988659130143328155990590108709713794583253323686355356512219061229636197885927258835226571319297308352230934484006197639625592087971234386001742614119317946288524516349575343597522485283906000542032088582043646950532639630385985319217159379913000142879141905099969565530694702807960713276894845659927803312770155623893892127451599296902730174376009710735758161389656270797836582256488031353066716635172987950448854471226597449927236184172841640111209332317049722869659569874196714141959835401796418444068891026981841656732128708017637486218786090173524036425924718502564851924717340390259248282032112075387681859362344399913313735645684525131229468282784360728881748147372112747036418378308364410128040328676209420026633482346143509117105276670245493297604407287182199289609254900080171095368953306931467191729590199363109109618828683456945716771345293252204756902270830478266505243340324828877091406917371244363787314164920400219556757173398748668149395792060530400633872912079249392256126285748793796259657854699829517626609309417076213461174150922612299942658509909739815101078137303456289178147820849027886955738533503625157087287391831669455397075444062908165633623616230849011917173994535718598409770737638239724998256861644166630982723063781225891358955048633229232741851699498876266677026907578098686784323407335765343701077746445802114304942791377887303588107097550867703017440867027391593474985628594939344739091341577631399711011114031231392355268858286239590222739798802836719470359138334346097704505528574751020940898407003617333219550156008932231022648658161473903774681072952056320551244912271864381014835634282966523463985953949176576786408020337836220233538960379978664849564796907967238406785655383464715057232716549617630853473306701852904885606863527445121198511795947547473084736520465867328457114967373145664842684299186357472668934663435131859827025004311417517867339721854899421107496540906158691502108225108606878323722157711420937080640504487833073951122223191857376281164771129574147051021933227085689827336672385780462357440219398403103894053177742661833002598347813276596599779500262101470481321560131349255581918937061811724247415920101784002187650019023113164778491907065101691880663970914566257787660257139627941284081248034057979564419991961345637080391063343278659875006722945435258511750736395209297602991695886580794249759902536380055710080977728337952498718259606078790355738625858597516649364990083397742948406390695711840139170928984527396432236103181667418006635667189873871634905950683958299923219653264060399588571782767511747924043969623045308763567170166295093013227497346173854101964306147690034349284712163842269859435320408715901523168064489459605434861066611056209626985578507010825633753454

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Kernel-checked evaluation of all 6822 arithmetic transitions.
This proves a reached checkpoint, not eventual halting. -/
theorem checkpoint_large :
    run 6822 (some (0, 0)) = some (checkpointCounter, 8) := by decide +kernel

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 3000 in
/-- A convenient decimal lower bound on the certified checkpoint. -/
theorem checkpoint_size : 8 * 10 ^ 2901 < checkpointCounter := by decide +kernel

/-- A transition from first counter at least two cannot halt or reset.
It decreases that counter by at most two. -/
theorem large_step (a b : Nat) (ha : 2 ≤ a) :
    ∃ a' b', step (some (a, b)) = some (a', b') ∧ a ≤ a' + 2 := by
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  simp only [step, if_neg h0, if_neg h1]
  split
  · exact ⟨a - 1, 8 * (b / 3) + 6, rfl, by omega⟩
  · split
    · exact ⟨a - 2, 8 * (b / 3) + 16, rfl, by omega⟩
    · exact ⟨a - 2, 8 * (b / 3) + 22, rfl, by omega⟩

/-- The second-counter update during the main phase. -/
def mainStep (b : Nat) : Nat :=
  if b % 3 = 0 then 8 * (b / 3) + 6
  else if b % 3 = 1 then 8 * (b / 3) + 16
  else 8 * (b / 3) + 22

/-- The counter decrement during the main phase. -/
def mainCost (b : Nat) : Nat := if b % 3 = 0 then 1 else 2

/-- Main-phase arithmetic agrees with the complete transition when `a ≥ 2`. -/
theorem main_step (a b : Nat) (ha : 2 ≤ a) :
    step (some (a, b)) = some (a - mainCost b, mainStep b) := by
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  simp only [step, mainCost, mainStep, if_neg h0, if_neg h1]
  repeat (first | split | rfl)

/-- Branch-dependent affine translation for exact same-residue batching. -/
def mainCorrection (b : Nat) : Nat :=
  if b % 3 = 0 then 18 else if b % 3 = 1 then 40 else 50

/-- Within the current residue branch, the translated counter multiplies
by `8/3`. The correction on both sides is the *current* branch correction. -/
theorem main_affine_identity (b : Nat) :
    3 * (5 * mainStep b + mainCorrection b) =
      8 * (5 * b + mainCorrection b) := by
  unfold mainStep mainCorrection
  by_cases h0 : b % 3 = 0
  · simp only [h0, if_pos]
    omega
  · by_cases h1 : b % 3 = 1
    · simp only [if_neg h0, if_pos h1]
      omega
    · simp only [if_neg h0, if_neg h1]
      have hr := Nat.mod_lt b (by decide : 0 < 3)
      omega

/-- An arbitrary large first counter certifies a long nonhalting prefix.
This is a lower bound only, and does not assume zero-phase termination. -/
theorem live_prefix (n a b : Nat) (h : 2 * n ≤ a) :
    ∃ a' b', run n (some (a, b)) = some (a', b') ∧ a ≤ a' + 2 * n := by
  induction n generalizing a b with
  | zero => exact ⟨a, b, rfl, by omega⟩
  | succ n ih =>
    obtain ⟨a₁, b₁, hs, hb⟩ := large_step a b (by omega)
    obtain ⟨a₂, b₂, hr, hb₂⟩ := ih a₁ b₁ (by omega)
    refine ⟨a₂, b₂, ?_, by omega⟩
    simpa only [run, hs] using hr

/-- Halting from `(a,b)` requires strictly more than `a/2` macro steps. -/
theorem halting_time_lower_bound (n a b : Nat)
    (h : run n (some (a, b)) = none) : a < 2 * n := by
  by_cases hn : a < 2 * n
  · exact hn
  obtain ⟨a', b', he, _⟩ := live_prefix n a b (by omega)
  rw [he] at h
  contradiction

/-- Every certified suffix shorter than half the large checkpoint counter
is still live. -/
theorem checkpoint_live_window (n : Nat) (hn : 2 * n ≤ checkpointCounter) :
    run (6822 + n) (some (0, 0)) ≠ none := by
  rw [run_add, checkpoint_large]
  obtain ⟨a, b, hs, _⟩ := live_prefix n checkpointCounter 8 hn
  rw [hs]
  intro h
  contradiction

/-- An explicit lower bound on any halting time of the arithmetic recurrence.
This certifies survival, and makes no eventual-halting assertion. -/
theorem blank_halting_time_lower_bound (n : Nat)
    (hn : run n (some (0, 0)) = none) :
    6822 + 4 * 10 ^ 2901 < n := by
  have hlive := checkpoint_live_window (4 * 10 ^ 2901) (by
    have hb := checkpoint_size
    omega)
  by_cases h : 6822 + 4 * 10 ^ 2901 < n
  · exact h
  have he : n + (6822 + 4 * 10 ^ 2901 - n) = 6822 + 4 * 10 ^ 2901 := by omega
  have hz := run_add n (6822 + 4 * 10 ^ 2901 - n) (some (0, 0))
  rw [he, hn, run_halt] at hz
  exact False.elim (hlive hz)

/-- The zero-phase update. It applies while the second counter is not
congruent to zero modulo three. -/
def zeroStep (b : Nat) : Nat := 8 * (b / 3) + 5

/-- Translating the zero-phase counter by three removes the additive term. -/
theorem zero_phase_conjugacy (b : Nat) :
    zeroStep b + 3 = 8 * ((b + 3) / 3) := by
  unfold zeroStep
  omega

/-- The same translation preserves the zero-phase stopping condition. -/
theorem zero_phase_stop (b : Nat) :
    (b + 3) % 3 = 0 ↔ b % 3 = 0 := by omega

end Autoproofs.LucysMoonlight
