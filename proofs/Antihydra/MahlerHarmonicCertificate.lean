import proofs.Antihydra.MahlerHarmonicBounds

namespace Antihydra.MahlerHarmonic

def localLow (w : ℕ) : ℚ :=
  if w=0 then 1 else
    let k := quadrant w
    let l := phaseLo w
    let r := phaseHi w
    match k with
    | 0 => cosLower l r+2*sinLower l r
    | 1 => 2*cosLower l r-sinUpper l r
    | 2 => -cosUpper l r-2*sinUpper l r
    | 3 => sinLower l r-2*cosUpper l r
    | _ => cosLower l r+2*sinLower l r

/-- A potential on the ten-bit states, in units of 1/10,000. -/
def potential (w : ℕ) : ℤ :=
  let block : Array ℤ := match w/32 with
    | 0 => #[-71944, -36464, -49612, -10539, -58864, -18458, -32344, 0, -63682, -25250, -37786, -2244, -46634, -8581, -20177, 0, -66708, -28994, -41540, -5506, -50701, -11186, -24693, 0, -56915, -16504, -30443, 0, -38651, -3058, -12150, 0]
    | 1 => #[-68574, -31557, -44294, -7046, -53531, -13259, -27193, 0, -59499, -19224, -32967, 0, -41191, -5233, -14720, 0, -62613, -23760, -36612, -1517, -45363, -7704, -18650, 0, -51418, -11615, -25434, 0, -33895, 0, -8690, 0]
    | 2 => #[-69752, -33226, -46655, -8216, -55357, -14991, -28939, 0, -60768, -21253, -34609, -365, -43615, -6239, -16449, 0, -64032, -25743, -38320, -2606, -47649, -8872, -20684, 0, -53299, -13043, -26973, 0, -35517, -877, -9852, 0]
    | 3 => #[-66059, -28124, -41178, -4779, -50281, -10611, -23698, 0, -56030, -15698, -29586, 0, -37957, -2335, -11752, 0, -59920, -19733, -33381, 0, -42288, -5596, -15258, 0, -48310, -9308, -21442, 0, -30550, 0, -6349, 0]
    | 4 => #[-70506, -34321, -48044, -8993, -56549, -16717, -30088, 0, -61763, -22594, -35684, -974, -45044, -7021, -18175, 0, -64947, -26661, -39823, -3571, -49034, -9647, -22029, 0, -54526, -14770, -28142, 0, -36579, -1497, -10623, 0]
    | 5 => #[-66921, -29282, -42645, -5748, -51632, -11525, -25023, 0, -57208, -17366, -30727, 0, -39465, -3299, -12984, 0, -60641, -21084, -34602, -290, -43739, -6141, -16879, 0, -49692, -10081, -22782, 0, -31680, 0, -7131, 0]
    | 6 => #[-68170, -30993, -45053, -6655, -53440, -13255, -26605, 0, -58934, -19091, -32413, 0, -41934, -4749, -14716, 0, -62129, -23095, -36518, -1264, -46070, -7314, -18606, 0, -51608, -11308, -24775, 0, -33347, -172, -8301, 0]
    | 7 => #[-64262, -26072, -39439, -2847, -48727, -9066, -21021, 0, -54038, -13963, -27267, 0, -36148, -1137, -10045, 0, -57644, -17797, -31151, 0, -40574, -3661, -13523, 0, -46740, -7753, -19254, 0, -28252, 0, -4885, 0]
    | 8 => #[-71453, -35042, -48433, -9510, -57905, -17697, -30846, 0, -62876, -23484, -36392, -1960, -45424, -7542, -19149, 0, -66006, -27444, -40226, -4215, -49546, -10162, -22922, 0, -55906, -15755, -28915, 0, -37277, -2492, -11385, 0]
    | 9 => #[-67943, -30046, -43034, -6003, -52439, -12517, -25900, 0, -58556, -18343, -31481, 0, -39869, -3943, -13974, 0, -61773, -21980, -35193, -1266, -44125, -6663, -17858, 0, -50278, -10595, -23670, 0, -32424, 0, -7652, 0]
    | 10 => #[-69168, -31743, -45435, -7176, -54309, -14246, -27388, 0, -59869, -20062, -33151, -148, -42330, -5395, -15702, 0, -63237, -23982, -36935, -2196, -46447, -7834, -19579, 0, -52201, -12301, -25654, 0, -34077, -644, -8819, 0]
    | 11 => #[-65333, -26562, -39845, -3490, -49105, -9711, -21917, 0, -54998, -14951, -28045, 0, -36565, -2019, -11016, 0, -58987, -18773, -31901, 0, -40976, -4305, -14512, 0, -47114, -8273, -20224, 0, -29023, 0, -5531, 0]
    | 12 => #[-69954, -32858, -46844, -7956, -55529, -15970, -28553, 0, -60895, -21332, -34247, -738, -43785, -5978, -17426, 0, -64183, -25304, -38460, -2832, -47841, -8613, -20874, 0, -53457, -14026, -26580, 0, -35160, -1247, -9660, 0]
    | 13 => #[-66227, -27736, -41336, -4457, -50484, -10789, -23313, 0, -56206, -16618, -29204, 0, -38097, -2651, -12244, 0, -59740, -20108, -33142, -74, -42451, -5273, -16132, 0, -48504, -9050, -21486, 0, -30171, 0, -6088, 0]
    | 14 => #[-67523, -29473, -43780, -5910, -52334, -12515, -25243, 0, -57976, -18342, -30916, 0, -40600, -3460, -13972, 0, -61273, -21739, -35089, -1022, -44820, -6272, -17858, 0, -50455, -10574, -23110, 0, -31866, 0, -7261, 0]
    | 15 => #[-63475, -24313, -38060, -2353, -47528, -8029, -20056, 0, -52948, -13221, -25983, 0, -34713, -900, -9295, 0, -56652, -17049, -29635, 0, -39213, -2894, -12781, 0, -45504, -6712, -18506, 0, -26691, 0, -3596, 0]
    | 16 => #[-71946, -35976, -49258, -9854, -58629, -17814, -31809, 0, -63527, -24649, -37314, -2451, -46268, -7889, -19543, 0, -66606, -28426, -41114, -4645, -50360, -10504, -24087, 0, -56653, -15848, -29889, 0, -38191, -2984, -11474, 0]
    | 17 => #[-68507, -31014, -43900, -6351, -53225, -12588, -26609, 0, -59273, -18585, -32440, 0, -40761, -4373, -14055, 0, -62440, -23149, -36126, -1754, -44981, -7010, -18008, 0, -51086, -10936, -24834, 0, -33377, -251, -7998, 0]
    | 18 => #[-69708, -32701, -46283, -7523, -55075, -14327, -28371, 0, -60565, -20625, -34099, -632, -43206, -5825, -15794, 0, -63882, -25145, -37853, -2687, -47285, -8181, -20052, 0, -52990, -12370, -26387, 0, -35017, -1131, -9164, 0]
    | 19 => #[-65945, -27549, -40742, -3919, -49929, -9926, -23086, 0, -55756, -15038, -29024, 0, -37486, -2509, -11072, 0, -59699, -19096, -32858, 0, -41864, -4735, -14596, 0, -47947, -8618, -20815, 0, -29997, 0, -5962, 0]
    | 20 => #[-70478, -33808, -47681, -8302, -56282, -16060, -29530, 0, -61575, -21975, -35187, -1226, -44650, -6326, -17526, 0, -64813, -26072, -39370, -3325, -48671, -8958, -21406, 0, -54232, -14103, -27567, 0, -36092, -1735, -9938, 0]
    | 21 => #[-66822, -28717, -42222, -4887, -51295, -10844, -24420, 0, -56950, -16712, -30176, 0, -39008, -3144, -12308, 0, -60436, -20455, -34091, -559, -43329, -5704, -16223, 0, -49331, -9394, -22163, 0, -31138, 0, -6436, 0]
    | 22 => #[-68095, -30444, -44652, -5959, -53126, -12581, -26016, 0, -58700, -18448, -31879, -128, -41497, -3889, -14049, 0, -61948, -22479, -36025, -1509, -45681, -6619, -17959, 0, -51269, -10626, -24170, 0, -32823, -457, -7608, 0]
    | 23 => #[-64117, -25476, -38976, -2845, -48364, -8375, -20392, 0, -53733, -13292, -26684, 0, -35652, -1386, -9358, 0, -57392, -17146, -30605, 0, -40122, -3386, -12850, 0, -46359, -7059, -18612, 0, -27677, 0, -4025, 0]
    | 24 => #[-71434, -34538, -48070, -8821, -57648, -17044, -30296, 0, -62699, -22870, -35903, -2201, -45040, -6847, -18505, 0, -65883, -26862, -39782, -3885, -49186, -9475, -22304, 0, -55623, -15092, -28346, 0, -36799, -2719, -10703, 0]
    | 25 => #[-67855, -29488, -42621, -5532, -52112, -11839, -25303, 0, -58308, -17694, -30937, 0, -39421, -3725, -13302, 0, -61578, -21356, -34690, -1525, -43725, -5967, -17206, 0, -49926, -9910, -23058, 0, -31890, -65, -6957, 0]
    | 26 => #[-69103, -31202, -45044, -6481, -54006, -13575, -26806, 0, -59645, -19424, -32625, -435, -41903, -4592, -15038, 0, -63066, -23372, -36451, -2431, -46068, -7141, -18938, 0, -51872, -11623, -25055, 0, -33561, -919, -8128, 0]
    | 27 => #[-65198, -25973, -39390, -3460, -48742, -9022, -21293, 0, -54703, -14283, -27469, 0, -36077, -2258, -10331, 0, -58745, -18127, -31362, 0, -40533, -3940, -13841, 0, -46743, -7580, -19586, 0, -28456, 0, -4674, 0]
    | 28 => #[-69905, -32329, -46467, -7263, -55241, -15304, -27981, 0, -60686, -20702, -33733, -1011, -43372, -5502, -16768, 0, -64028, -24703, -37989, -3050, -47475, -7921, -20240, 0, -53142, -13352, -25991, 0, -34656, -1506, -8971, 0]
    | 29 => #[-66107, -27157, -40895, -4028, -50127, -10103, -22698, 0, -55927, -15956, -28638, 0, -37622, -2875, -11563, 0, -59514, -19469, -32614, -364, -42021, -4518, -15467, 0, -48140, -8359, -20857, 0, -29614, 0, -5638, 0]
    | 30 => #[-67428, -28910, -43361, -5048, -52000, -11835, -24641, 0, -57721, -17689, -30367, 0, -40145, -3442, -13297, 0, -61071, -21112, -34579, -1288, -44411, -5866, -17202, 0, -50095, -9887, -22493, 0, -31327, -281, -6566, 0]
    | 31 => #[-63309, -23705, -37579, -2584, -47153, -7336, -19417, 0, -52623, -12543, -25387, 0, -34200, -1170, -8604, 0, -56379, -16389, -29073, 0, -38744, -3111, -12102, 0, -45104, -6016, -17854, 0, -26103, 0, -3522, 0]
    | _ => #[]
  block[w%32]?.getD 0

def edgeCheck (w : ℕ) : Prop :=
  quadrant w ≤ 4 ∧ -1 ≤ phaseLo w ∧ phaseHi w ≤ 1 ∧
  (potential (w/2):ℚ) - potential (w%1024) ≤
    10000*(3*(w%2:ℕ)+2*localLow w-2)

instance (w : ℕ) : Decidable (edgeCheck w) := by unfold edgeCheck; infer_instance

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem edges_0 : ∀ i : Fin 32, edgeCheck (0+i) := by decide +kernel
private theorem edges_1 : ∀ i : Fin 32, edgeCheck (32+i) := by decide +kernel
private theorem edges_2 : ∀ i : Fin 32, edgeCheck (64+i) := by decide +kernel
private theorem edges_3 : ∀ i : Fin 32, edgeCheck (96+i) := by decide +kernel
private theorem edges_4 : ∀ i : Fin 32, edgeCheck (128+i) := by decide +kernel
private theorem edges_5 : ∀ i : Fin 32, edgeCheck (160+i) := by decide +kernel
private theorem edges_6 : ∀ i : Fin 32, edgeCheck (192+i) := by decide +kernel
private theorem edges_7 : ∀ i : Fin 32, edgeCheck (224+i) := by decide +kernel
private theorem edges_8 : ∀ i : Fin 32, edgeCheck (256+i) := by decide +kernel
private theorem edges_9 : ∀ i : Fin 32, edgeCheck (288+i) := by decide +kernel
private theorem edges_10 : ∀ i : Fin 32, edgeCheck (320+i) := by decide +kernel
private theorem edges_11 : ∀ i : Fin 32, edgeCheck (352+i) := by decide +kernel
private theorem edges_12 : ∀ i : Fin 32, edgeCheck (384+i) := by decide +kernel
private theorem edges_13 : ∀ i : Fin 32, edgeCheck (416+i) := by decide +kernel
private theorem edges_14 : ∀ i : Fin 32, edgeCheck (448+i) := by decide +kernel
private theorem edges_15 : ∀ i : Fin 32, edgeCheck (480+i) := by decide +kernel
private theorem edges_16 : ∀ i : Fin 32, edgeCheck (512+i) := by decide +kernel
private theorem edges_17 : ∀ i : Fin 32, edgeCheck (544+i) := by decide +kernel
private theorem edges_18 : ∀ i : Fin 32, edgeCheck (576+i) := by decide +kernel
private theorem edges_19 : ∀ i : Fin 32, edgeCheck (608+i) := by decide +kernel
private theorem edges_20 : ∀ i : Fin 32, edgeCheck (640+i) := by decide +kernel
private theorem edges_21 : ∀ i : Fin 32, edgeCheck (672+i) := by decide +kernel
private theorem edges_22 : ∀ i : Fin 32, edgeCheck (704+i) := by decide +kernel
private theorem edges_23 : ∀ i : Fin 32, edgeCheck (736+i) := by decide +kernel
private theorem edges_24 : ∀ i : Fin 32, edgeCheck (768+i) := by decide +kernel
private theorem edges_25 : ∀ i : Fin 32, edgeCheck (800+i) := by decide +kernel
private theorem edges_26 : ∀ i : Fin 32, edgeCheck (832+i) := by decide +kernel
private theorem edges_27 : ∀ i : Fin 32, edgeCheck (864+i) := by decide +kernel
private theorem edges_28 : ∀ i : Fin 32, edgeCheck (896+i) := by decide +kernel
private theorem edges_29 : ∀ i : Fin 32, edgeCheck (928+i) := by decide +kernel
private theorem edges_30 : ∀ i : Fin 32, edgeCheck (960+i) := by decide +kernel
private theorem edges_31 : ∀ i : Fin 32, edgeCheck (992+i) := by decide +kernel
private theorem edges_32 : ∀ i : Fin 32, edgeCheck (1024+i) := by decide +kernel
private theorem edges_33 : ∀ i : Fin 32, edgeCheck (1056+i) := by decide +kernel
private theorem edges_34 : ∀ i : Fin 32, edgeCheck (1088+i) := by decide +kernel
private theorem edges_35 : ∀ i : Fin 32, edgeCheck (1120+i) := by decide +kernel
private theorem edges_36 : ∀ i : Fin 32, edgeCheck (1152+i) := by decide +kernel
private theorem edges_37 : ∀ i : Fin 32, edgeCheck (1184+i) := by decide +kernel
private theorem edges_38 : ∀ i : Fin 32, edgeCheck (1216+i) := by decide +kernel
private theorem edges_39 : ∀ i : Fin 32, edgeCheck (1248+i) := by decide +kernel
private theorem edges_40 : ∀ i : Fin 32, edgeCheck (1280+i) := by decide +kernel
private theorem edges_41 : ∀ i : Fin 32, edgeCheck (1312+i) := by decide +kernel
private theorem edges_42 : ∀ i : Fin 32, edgeCheck (1344+i) := by decide +kernel
private theorem edges_43 : ∀ i : Fin 32, edgeCheck (1376+i) := by decide +kernel
private theorem edges_44 : ∀ i : Fin 32, edgeCheck (1408+i) := by decide +kernel
private theorem edges_45 : ∀ i : Fin 32, edgeCheck (1440+i) := by decide +kernel
private theorem edges_46 : ∀ i : Fin 32, edgeCheck (1472+i) := by decide +kernel
private theorem edges_47 : ∀ i : Fin 32, edgeCheck (1504+i) := by decide +kernel
private theorem edges_48 : ∀ i : Fin 32, edgeCheck (1536+i) := by decide +kernel
private theorem edges_49 : ∀ i : Fin 32, edgeCheck (1568+i) := by decide +kernel
private theorem edges_50 : ∀ i : Fin 32, edgeCheck (1600+i) := by decide +kernel
private theorem edges_51 : ∀ i : Fin 32, edgeCheck (1632+i) := by decide +kernel
private theorem edges_52 : ∀ i : Fin 32, edgeCheck (1664+i) := by decide +kernel
private theorem edges_53 : ∀ i : Fin 32, edgeCheck (1696+i) := by decide +kernel
private theorem edges_54 : ∀ i : Fin 32, edgeCheck (1728+i) := by decide +kernel
private theorem edges_55 : ∀ i : Fin 32, edgeCheck (1760+i) := by decide +kernel
private theorem edges_56 : ∀ i : Fin 32, edgeCheck (1792+i) := by decide +kernel
private theorem edges_57 : ∀ i : Fin 32, edgeCheck (1824+i) := by decide +kernel
private theorem edges_58 : ∀ i : Fin 32, edgeCheck (1856+i) := by decide +kernel
private theorem edges_59 : ∀ i : Fin 32, edgeCheck (1888+i) := by decide +kernel
private theorem edges_60 : ∀ i : Fin 32, edgeCheck (1920+i) := by decide +kernel
private theorem edges_61 : ∀ i : Fin 32, edgeCheck (1952+i) := by decide +kernel
private theorem edges_62 : ∀ i : Fin 32, edgeCheck (1984+i) := by decide +kernel
private theorem edges_63 : ∀ i : Fin 32, edgeCheck (2016+i) := by decide +kernel

theorem edge_certificate (w : ℕ) (hw : w<2048) : edgeCheck w := by
  let f : Fin 32 := ⟨w%32,by omega⟩
  have split : w=32*(w/32)+(f:ℕ) := by dsimp [f]; omega
  have h : w/32 < 64 := by omega
  interval_cases i : w/32
  · rw [split]; exact edges_0 f
  · rw [split]; exact edges_1 f
  · rw [split]; exact edges_2 f
  · rw [split]; exact edges_3 f
  · rw [split]; exact edges_4 f
  · rw [split]; exact edges_5 f
  · rw [split]; exact edges_6 f
  · rw [split]; exact edges_7 f
  · rw [split]; exact edges_8 f
  · rw [split]; exact edges_9 f
  · rw [split]; exact edges_10 f
  · rw [split]; exact edges_11 f
  · rw [split]; exact edges_12 f
  · rw [split]; exact edges_13 f
  · rw [split]; exact edges_14 f
  · rw [split]; exact edges_15 f
  · rw [split]; exact edges_16 f
  · rw [split]; exact edges_17 f
  · rw [split]; exact edges_18 f
  · rw [split]; exact edges_19 f
  · rw [split]; exact edges_20 f
  · rw [split]; exact edges_21 f
  · rw [split]; exact edges_22 f
  · rw [split]; exact edges_23 f
  · rw [split]; exact edges_24 f
  · rw [split]; exact edges_25 f
  · rw [split]; exact edges_26 f
  · rw [split]; exact edges_27 f
  · rw [split]; exact edges_28 f
  · rw [split]; exact edges_29 f
  · rw [split]; exact edges_30 f
  · rw [split]; exact edges_31 f
  · rw [split]; exact edges_32 f
  · rw [split]; exact edges_33 f
  · rw [split]; exact edges_34 f
  · rw [split]; exact edges_35 f
  · rw [split]; exact edges_36 f
  · rw [split]; exact edges_37 f
  · rw [split]; exact edges_38 f
  · rw [split]; exact edges_39 f
  · rw [split]; exact edges_40 f
  · rw [split]; exact edges_41 f
  · rw [split]; exact edges_42 f
  · rw [split]; exact edges_43 f
  · rw [split]; exact edges_44 f
  · rw [split]; exact edges_45 f
  · rw [split]; exact edges_46 f
  · rw [split]; exact edges_47 f
  · rw [split]; exact edges_48 f
  · rw [split]; exact edges_49 f
  · rw [split]; exact edges_50 f
  · rw [split]; exact edges_51 f
  · rw [split]; exact edges_52 f
  · rw [split]; exact edges_53 f
  · rw [split]; exact edges_54 f
  · rw [split]; exact edges_55 f
  · rw [split]; exact edges_56 f
  · rw [split]; exact edges_57 f
  · rw [split]; exact edges_58 f
  · rw [split]; exact edges_59 f
  · rw [split]; exact edges_60 f
  · rw [split]; exact edges_61 f
  · rw [split]; exact edges_62 f
  · rw [split]; exact edges_63 f

theorem potential_lower : ∀ w : Fin 1024, -71946 ≤ potential w := by decide +kernel

end Antihydra.MahlerHarmonic
