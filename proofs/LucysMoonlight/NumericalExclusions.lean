-- Source JSON SHA-256: c4bddcc1fc4e403d4b2bcbcea7fff9a1c8279e8612b874a2314f721020c99137
-- Generated endpoint numerals are untrusted until kernel-checked.


import proofs.LucysMoonlight.NumericalExclusions.Chunk032

set_option maxRecDepth 100000

set_option maxHeartbeats 0

/-! These numerical exclusions rule out membership in any
main-phase certificate. They do not establish nonhalting of these starts. -/

namespace Autoproofs.LucysMoonlight.NumericalExclusions

open JointOrbit

theorem excludes_00 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 3906 8 :=
  rejects_of_checkpoint hI 2368 state003.1 state003.2 3906
    checkpoint003 (by decide +kernel) (by decide +kernel)

theorem excludes_01 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 10467 8 :=
  rejects_of_checkpoint hI 6304 state008.1 state008.2 10467
    checkpoint008 (by decide +kernel) (by decide +kernel)

theorem excludes_02 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 17028 8 :=
  rejects_of_checkpoint hI 10255 state013.1 state013.2 17028
    checkpoint013 (by decide +kernel) (by decide +kernel)

theorem excludes_03 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 23589 8 :=
  rejects_of_checkpoint hI 14193 state018.1 state018.2 23589
    checkpoint018 (by decide +kernel) (by decide +kernel)

theorem excludes_04 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 30150 8 :=
  rejects_of_checkpoint hI 18129 state023.1 state023.2 30150
    checkpoint023 (by decide +kernel) (by decide +kernel)

theorem excludes_05 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 36711 8 :=
  rejects_of_checkpoint hI 22047 state028.1 state028.2 36711
    checkpoint028 (by decide +kernel) (by decide +kernel)

theorem excludes_06 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 43272 8 :=
  rejects_of_checkpoint hI 25977 state032.1 state032.2 43272
    checkpoint032 (by decide +kernel) (by decide +kernel)

theorem excludes_07 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 49833 8 :=
  rejects_of_checkpoint hI 29920 state037.1 state037.2 49833
    checkpoint037 (by decide +kernel) (by decide +kernel)

theorem excludes_08 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 56394 8 :=
  rejects_of_checkpoint hI 33849 state042.1 state042.2 56394
    checkpoint042 (by decide +kernel) (by decide +kernel)

theorem excludes_09 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 62955 8 :=
  rejects_of_checkpoint hI 37820 state047.1 state047.2 62955
    checkpoint047 (by decide +kernel) (by decide +kernel)

theorem excludes_10 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 69516 8 :=
  rejects_of_checkpoint hI 41731 state052.1 state052.2 69516
    checkpoint052 (by decide +kernel) (by decide +kernel)

theorem excludes_11 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 76077 8 :=
  rejects_of_checkpoint hI 45668 state057.1 state057.2 76077
    checkpoint057 (by decide +kernel) (by decide +kernel)

theorem excludes_12 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 82638 8 :=
  rejects_of_checkpoint hI 49598 state062.1 state062.2 82638
    checkpoint062 (by decide +kernel) (by decide +kernel)

theorem excludes_13 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 89199 8 :=
  rejects_of_checkpoint hI 53538 state067.1 state067.2 89199
    checkpoint067 (by decide +kernel) (by decide +kernel)

theorem excludes_14 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 95760 8 :=
  rejects_of_checkpoint hI 57523 state072.1 state072.2 95760
    checkpoint072 (by decide +kernel) (by decide +kernel)

theorem excludes_15 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 102321 8 :=
  rejects_of_checkpoint hI 61481 state077.1 state077.2 102321
    checkpoint077 (by decide +kernel) (by decide +kernel)

theorem excludes_16 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 108882 8 :=
  rejects_of_checkpoint hI 65413 state082.1 state082.2 108882
    checkpoint082 (by decide +kernel) (by decide +kernel)

theorem excludes_17 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 115443 8 :=
  rejects_of_checkpoint hI 69338 state087.1 state087.2 115443
    checkpoint087 (by decide +kernel) (by decide +kernel)

theorem excludes_18 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 122004 8 :=
  rejects_of_checkpoint hI 73264 state092.1 state092.2 122004
    checkpoint092 (by decide +kernel) (by decide +kernel)

theorem excludes_19 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 128565 8 :=
  rejects_of_checkpoint hI 77209 state097.1 state097.2 128565
    checkpoint097 (by decide +kernel) (by decide +kernel)

theorem excludes_20 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 135126 8 :=
  rejects_of_checkpoint hI 81153 state102.1 state102.2 135126
    checkpoint102 (by decide +kernel) (by decide +kernel)

theorem excludes_21 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 141687 8 :=
  rejects_of_checkpoint hI 85081 state107.1 state107.2 141687
    checkpoint107 (by decide +kernel) (by decide +kernel)

theorem excludes_22 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 148248 8 :=
  rejects_of_checkpoint hI 89059 state112.1 state112.2 148248
    checkpoint112 (by decide +kernel) (by decide +kernel)

theorem excludes_23 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 154809 8 :=
  rejects_of_checkpoint hI 92997 state116.1 state116.2 154809
    checkpoint116 (by decide +kernel) (by decide +kernel)

theorem excludes_24 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 161370 8 :=
  rejects_of_checkpoint hI 96946 state121.1 state121.2 161370
    checkpoint121 (by decide +kernel) (by decide +kernel)

theorem excludes_25 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 167931 8 :=
  rejects_of_checkpoint hI 100868 state126.1 state126.2 167931
    checkpoint126 (by decide +kernel) (by decide +kernel)

theorem excludes_26 {I : Nat → Nat → Prop}
    (hI : MainPhaseCertificate I) : ¬ I 174492 8 :=
  rejects_of_checkpoint hI 104817 state131.1 state131.2 174492
    checkpoint131 (by decide +kernel) (by decide +kernel)

/-- All 27 bounded numerical witnesses, checked through one shared orbit. -/
theorem excludes_all {I : Nat → Nat → Prop} (hI : MainPhaseCertificate I) :
    ∀ q, q < 27 → ¬ I (3906+6561*q) 8 := by
  intro q hq
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 25 ∨ q = 26 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact excludes_00 hI
  · exact excludes_01 hI
  · exact excludes_02 hI
  · exact excludes_03 hI
  · exact excludes_04 hI
  · exact excludes_05 hI
  · exact excludes_06 hI
  · exact excludes_07 hI
  · exact excludes_08 hI
  · exact excludes_09 hI
  · exact excludes_10 hI
  · exact excludes_11 hI
  · exact excludes_12 hI
  · exact excludes_13 hI
  · exact excludes_14 hI
  · exact excludes_15 hI
  · exact excludes_16 hI
  · exact excludes_17 hI
  · exact excludes_18 hI
  · exact excludes_19 hI
  · exact excludes_20 hI
  · exact excludes_21 hI
  · exact excludes_22 hI
  · exact excludes_23 hI
  · exact excludes_24 hI
  · exact excludes_25 hI
  · exact excludes_26 hI


#print axioms excludes_all

end Autoproofs.LucysMoonlight.NumericalExclusions
