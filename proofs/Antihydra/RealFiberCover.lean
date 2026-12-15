import proofs.Antihydra.AcceleratedTerminalForest
import proofs.Antihydra.MahlerOrbit

namespace Antihydra.RealFiberCover

open AcceleratedTerminalForest

/-- Real residual at the beginning of a word with terminal residual z. -/
noncomputable def backward : List Bool → ℝ → ℝ
  | [], z => z
  | b::w,z => ((b.toNat:ℝ)+2*backward w z)/3

theorem backward_append (a b : List Bool) (z : ℝ) :
    backward (a++b) z=backward a (backward b z) := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [backward,ih]

theorem backward_range (w : List Bool) {z : ℝ} (lo : 0<z) (hi : z<1) :
    0<backward w z ∧ backward w z<1 := by
  induction w with
  | nil => exact ⟨lo,hi⟩
  | cons b w ih => cases b <;> simp [backward] <;> constructor <;> linarith

theorem affine (w : List Bool) (z : ℝ) :
    (3:ℝ)^w.length*backward w z = (payload w:ℝ)+2^w.length*z := by
  induction w with
  | nil => simp [backward,payload]
  | cons b w ih =>
    simp only [List.length_cons,pow_succ,backward,payload,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith only [ih,congrArg (fun v : ℝ => 2*v) ih]

private def readWord : ℕ → ℕ → List Bool
  | 0,_ => []
  | m+1,a => (a%2==1)::readWord m (a/2)

private def pieces : List (ℕ × ℕ) := [
  (1,0), (4,1), (8,9), (12,137), (16,2185), (16,305),
  (20,33073), (24,557361), (24,540822), (24,65894), (24,295217), (24,278678),
  (24,84105), (24,66257), (28,8454865), (32,142672593), (32,12861590), (28,1343793),
  (28,411785), (28,2134793), (20,10377), (20,16689), (24,540977), (16,1161),
  (20,33929), (20,4246), (24,528534), (28,8917142), (28,1344649), (32,135562377),
  (36,2283046025), (32,34740361), (32,3172489), (28,533201), (24,165001), (28,8553609),
  (24,266390), (20,17545), (20,4401), (24,528689), (28,8917297), (28,8458390),
  (32,142676118), (32,17319473), (28,4233353), (28,74449), (28,4264086), (32,138481814),
  (32,35670793), (32,4818057), (32,71372950), (32,33628881), (24,3350), (24,266545),
  (28,8655153), (24,698), (24,24881), (28,8413489), (28,1197193), (28,2097850),
  (28,4219185), (32,138436913), (32,6558001), (36,2154041649), (36,36455561), (24,135473),
  (28,8524081), (28,15625), (28,331926), (28,4329777), (24,17174), (24,37014),
  (28,8425622), (28,1184049), (32,135401777), (32,70842), (28,410761), (28,2114326),
  (20,9353), (24,533641), (28,8922249), (28,13590), (32,134231318), (36,2281714966),
  (36,268804401), (32,4326074), (28,1053393), (24,50313), (28,8438921), (24,271497),
  (24,11017), (28,8399625), (28,214153), (28,332081), (28,4205321), (28,168086),
  (28,2368649), (28,284809), (32,134502537), (32,33722518), (32,1051558), (32,2626257),
  (36,2150109905), (32,1071665), (24,37169), (24,20630), (28,8409238), (28,8529033),
  (32,142746761), (28,2134321), (28,4214934), (28,4334729), (32,138552457), (32,1073510),
  (32,8660529), (28,535305), (28,201009), (32,134418737), (36,2281902385), (28,2117782),
  (28,2237577), (28,153737), (32,134371465), (28,312457), (32,134530185), (32,8589617),
  (32,33708169), (32,366729), (32,67421321), (32,738441), (32,1099313), (28,135889),
  (28,51977), (28,1069206), (28,82710), (32,134300438), (32,8701065), (32,34623638),
  (32,68297865), (32,67191574), (36,2214675222), (36,1142039689), (36,27283606), (36,277136521),
  (36,33714953), (32,6431881), (36,2153915529), (32,16829193), (32,34743433), (32,5280049),
  (36,2152763697), (36,2165330070), (32,4348041), (20,1801), (24,526089), (24,526486),
  (24,14473), (28,8403081), (32,142620809), (32,705673), (32,67260566), (24,263945),
  (24,264342), (28,8652950), (28,4215089), (32,138432817), (32,298262), (36,2147781910),
  (32,33825558), (32,71323953), (28,1063049), (28,76553), (32,134294281), (32,12846857),
  (28,2117937), (24,42121), (28,8430729), (24,132873), (24,133270), (20,2353),
  (20,122), (24,524410), (24,264497), (24,267401), (24,6921), (24,262266),
  (24,25737), (24,133425), (16,649), (20,33417), (24,557705), (28,8946313),
  (28,1245833), (28,103561), (32,134321289), (28,1065082), (28,35537), (32,134253265),
  (20,3209), (12,73), (16,2121), (16,86), (20,32854), (20,18505),
  (20,2225), (24,526513), (28,8915121), (20,16470), (24,540758), (24,28745),
  (28,8417353), (24,34441), (24,278614), (24,84041), (24,2278), (28,8390886),
  (28,268937), (20,10313), (24,534601), (24,41353), (28,8429961), (24,51273),
  (16,1097), (20,33865), (20,4182), (24,528470), (28,8917078), (28,1344585),
  (32,135562313), (32,2396553), (32,3172425), (32,68453449), (32,1770569), (32,42471510),
  (32,6587465), (28,4722774), (24,2710), (24,266326), (20,17481), (20,1201),
  (20,2441), (24,526729), (24,5769), (28,8394377), (24,634), (28,8389242),
  (24,264585), (24,132273), (20,406), (20,9289), (24,533577), (28,8922185),
  (32,143139913), (28,2165129), (24,50249), (24,131478), (24,271433), (28,8660041),
  (28,2147401), (32,136365129), (32,75768905), (32,71434646), (28,274825), (24,33969),
  (12,14), (16,2062), (20,34830), (20,2633), (24,526921), (20,8305),
  (20,598), (24,524886), (24,12873), (28,8401481), (28,1052041), (32,135269769),
  (32,9570889), (32,459657), (24,280590), (16,329), (16,1038), (20,33806),
  (20,1609), (24,525897), (28,8914505), (12,41), (16,2089), (16,54),
  (20,32822), (16,201), (8,5)]

private def norm (w : List Bool) := 3^(36-w.length)
private def left (w : List Bool) := 2*norm w*payload w
private def right (w : List Bool) := left w+norm w*2^w.length

/-- Check the intervals in sequence on the integer scale 2·3^36. -/
def cap (w : List Bool) : Bool :=
  (List.range (w.length+1)).all (fun k => decide (4*(w.take k).count true≤k+16))

theorem cap_sound {w : List Bool} (ok : cap w=true) (k : ℕ) (hk : k≤w.length) :
    4*(w.take k).count true≤k+16 := by
  exact of_decide_eq_true (List.all_eq_true.mp ok k (List.mem_range.mpr (by omega)))

private def covers (a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (3^36≤a)
  | h::t =>
    let w := readWord h.1 h.2
    decide (0<w.length ∧ w.length≤36 ∧ 4*w.count true≤w.length ∧ cap w=true ∧ left w≤a) &&
      covers (max a (right w)) t

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem verified : covers 0 pieces=true := by decide +kernel

private theorem realize (w : List Bool) (len : w.length≤36) {x : ℝ}
    (lo : (left w:ℝ)<2*3^36*x) (hi : 2*3^36*x≤(right w:ℝ)) :
    ∃ z : ℝ, 0<z ∧ z≤1/2 ∧ backward w z=x := by
  let A := (2:ℝ)^w.length
  let B := (3:ℝ)^w.length
  let C := (norm w:ℝ)
  have a : 0<A := by dsimp [A]; positivity
  have b : 0<B := by dsimp [B]; positivity
  have c : 0<C := by dsimp [C,norm]; positivity
  have denom : (3:ℝ)^36=C*B := by
    dsimp [C,B,norm]; push_cast
    rw [←pow_add,Nat.sub_add_cancel len]
  have low : (left w:ℝ)=2*C*(payload w:ℝ) := by simp [C,left]
  have high : (right w:ℝ)=2*C*(payload w:ℝ)+C*A := by simp [C,A,right,left]
  rw [denom,low] at lo
  rw [denom,high] at hi
  let z := (B*x-(payload w:ℝ))/A
  have eq : A*z=B*x-(payload w:ℝ) := by dsimp [z]; field_simp
  have l : (payload w:ℝ)<B*x := by
    by_contra! bad
    nlinarith only [lo,mul_le_mul_of_nonneg_left bad c.le]
  have h : 2*(B*x-(payload w:ℝ))≤A := by
    by_contra! bad
    nlinarith only [hi,mul_lt_mul_of_pos_left bad c]
  refine ⟨z,?_,?_,?_⟩
  · exact div_pos (sub_pos.mpr l) a
  · apply (div_le_iff₀ a).mpr
    linarith only [h]
  · have good := affine w z
    change B*backward w z=(payload w:ℝ)+A*z at good
    apply (mul_left_cancel₀ (ne_of_gt b))
    linarith only [good,eq]

private theorem sound {a : ℕ} (ws : List (ℕ × ℕ)) (ok : covers a ws=true)
    (x : ℝ) (beginning : (a:ℝ)<2*3^36*x) (upper : x≤1/2) :
    ∃ w : List Bool, 0<w.length ∧ w.length≤36 ∧ 4*w.count true≤w.length ∧ cap w=true ∧
      ∃ z : ℝ, 0<z ∧ z≤1/2 ∧ backward w z=x := by
  induction ws generalizing a with
  | nil =>
    have e : 3^36≤a := of_decide_eq_true ok
    have f : (3:ℝ)^36≤a := by exact_mod_cast e
    linarith
  | cons p t ih =>
    let w := readWord p.1 p.2
    obtain ⟨⟨l,h,weight,capw,leftmost⟩,remaining⟩ :
      (0<w.length ∧ w.length≤36 ∧ 4*w.count true≤w.length ∧ cap w=true ∧ left w≤a) ∧
      covers (max a (right w)) t=true := by simpa only [covers,Bool.and_eq_true,decide_eq_true_eq,w] using ok
    by_cases hi : 2*(3:ℝ)^36*x≤right w
    · have leftBound : (left w:ℝ)≤a := by exact_mod_cast leftmost
      exact ⟨w,l,h,weight,capw,realize w h (leftBound.trans_lt beginning) hi⟩
    · apply ih remaining
      push_cast
      exact max_lt beginning (lt_of_not_ge hi)

theorem quarter_cover_prefix {x : ℝ} (lo : 0<x) (hi : x≤1/2) :
    ∃ w : List Bool, 0<w.length ∧ w.length≤36 ∧ 4*w.count true≤w.length ∧ cap w=true ∧
      ∃ z : ℝ, 0<z ∧ z≤1/2 ∧ backward w z=x :=
  sound pieces verified x (by norm_num; positivity) hi

theorem quarter_cover {x : ℝ} (lo : 0<x) (hi : x≤1/2) :
    ∃ w : List Bool, 0<w.length ∧ w.length≤36 ∧ 4*w.count true≤w.length ∧
      ∃ z : ℝ, 0<z ∧ z≤1/2 ∧ backward w z=x := by
  obtain ⟨w,a,b,c,_,h⟩ := quarter_cover_prefix lo hi
  exact ⟨w,a,b,c,h⟩

#print axioms quarter_cover_prefix
#print axioms quarter_cover

end Antihydra.RealFiberCover
