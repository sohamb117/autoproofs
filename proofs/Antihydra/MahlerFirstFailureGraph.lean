import proofs.Antihydra.MahlerOptimalWord

namespace Antihydra.MahlerFirstFailure

open MahlerOptimalWord

/-- Longest path excess on the ten-bit overlap graph; sixteen bits per state. -/
private def packed : ℕ := 0x23a000002451000056f4000016fd0000563b0000388f0000889100000cef00004671000032f9000088c90000285b00006bc50000400d0000b22b000005cf00003a0d00002e9500007c1f000022f30000664900003e190000afdf00001a2300005adf00003a270000964b000031ed000070290000425f0b6ed26d000000e50000310900002b5b000070f900001f29000061ad00003c7f0000a74d000015e9000054a1000037ff000093b300002ef700006ff3000041d50272caed00000f3d00004a3f0000345300008c3900002a1700006d39000040950000b497000022050000653300003db9000094fb0000372100006efb000057512434e6d10000000000002ab7000029150000686100001c8500005e3100003b4b00009f7b000012ff000050350000366f000090e900002cdd00006f69000041570000c71d00000c29000045230000328300008789000027c300006b3f00003fdd0000b49b00001f7b0000621700003ca3000096810000358100006fb3000045b51674dba30000076b00003ced00002f9b00007f3f0000242b000067a700003e930000b1cd00001b8300005ccd00003acf000096bf000032dd0000702b000042810208c923000015310000538d0000379f0000931300002e7300006fd9000041b70000aee5000026dd00006a6b00003f8f0000905100003a1100008223000068012f5cef41000000000000265f000027830000624b00001ab700005baf00003a6d0000988f0000110100004d150000355300008e9100002b6700006e39000040f50000c24700000a11000041910000313f000084010000262b000069bf00003f510000b3eb00001dbd00005fd500003bdb0000970f0000345b00006fff000044d31654db9d000005450000391500002e3b00007b0b0000228b000065d100003def0000af1d000019ad00005a35000039ed000096190000319b0000702b0000425302fccacb0000133d00005097000036910000912b00002d0b00006f77000041630000b1eb00002545000068d500003eff00009213000039230000707f0000593d24bee5fb000001ff0000331700002c17000073ad00002005000062c500003cdf0000a97d000016dd0000560f0000387f0000946f00002fa50000700f000041f902facb2b0000104100004be1000034e700008d9900002ad900006dd1000040cd0000b457000022d90000662b00003e0f00009465000037a700006eab000044d71332d64300000ba50000444100003233000086ab0000275d00006ae100003fbb0000b48500001f0d0000618b00003c73000096ad0000353900006fc7000042bd0000c009000018fb0000593300003993000095c5000031210000702d0000423f0000b98f000029ff00006d270000408f0000adf100003bc7000097b10000761f384cf3c500000000000025220000267300005e0f0000197d000059ed000039d30000938b00000fa900004aed0000349100008ccf00002a6900006d79000040ad0000be1d000008a900003f1d000030610000818b0000251b000068a900003eef0000b2f700001c8f00005e3f00003b4f000096f7000033910000701d000042971482da67000003d10000367100002d4b0000780d0000216f0000648100003d790000acd700001871000058650000394d00009577000030bf000070290000422f02f2cb2d000011eb00004e89000035d700008faf00002c1500006eb5000041230000b37500002433000067af00003e97000093350000387d00007069000059372520e735000000850000305900002b1d0000700f00001edf0000614f00003c5d0000a6830000159700005425000037d50000936d00002ebd00006fe9000041c70226cab700000ee7000049b10000342100008bbd000029d700006d05000040810000b49f000021bf000064e100003d9b00009531000036f500006f13000045c51550d92100000a3f000041dd0000315b000084510000264d000069df00003f5d0000b40100001de30000600700003bed000097070000347500006ff9000042af0000c437000017bd00005759000038f1000095090000304100007021000042170000ad17000028f900006c4f0000403f0000a43700003b3b000090d1000070e93478f1090000000000002c230000299900006a5b00001d1d00005eff00003b910000a161000013a500005137000036cb0000919900002d5700006f8f000041750000c85900000cd90000464b000032ed000088a70000284900006bb7000040070000b4a30000200f000062cf00003ce30000963d000035df00006f91000045d51670db4b0000082100003e2f0000300d00008091000024b30000683b00003ec90000b27f00001c1d00005da100003b190000971100003345000070250000428f017ac855000015d500005483000037f5000093a100002ee900006ff1000041d10000adcd0000276500006ae900003fbd000096a900003a5d000086250000694d2ed6ecf5000004e70000386d00002e0100007a4f000022430000657d00003dd10000ae950000195f000059c3000039c5000095f5000031650000702d0000424b030ecaf9000012e90000501300003663000090cf00002ccd00006f63000041530000b257000025010000688d00003ee50000925d000038f90000773500005d91269ee6e500000e65000048db000033d500008b010000297500006cb5000040650000b4a5000021530000645f00003d6d0000957d000036b100006f3500004d1d1ad2dded00001b6f00005cb100003ac7000096b7000032cf0000702b000042810a4ed0bf00002bfd00006ea30000411d0000bd9f00003cd10000a27100007d2f3c70f599

def price (u : ℕ) : ℤ := ((packed >>> (16*u)) % 65536 : ℕ)

/-- Two adjacent even digits differ precisely when this contribution is one. -/
def sw (w : ℕ) : ℕ := if w%2 = w/2%2 then 0 else 1

def edge (w : ℕ) : Prop :=
  2*score w+944*(w%2:ℕ)+4317*(sw w:ℤ)+price (w/2) ≤ 20946+price (w%1024)

instance (w : ℕ) : Decidable (edge w) := inferInstanceAs (Decidable (_ ≤ _))

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem chunk0 : ∀ j : Fin 32, edge (0+j) := by decide +kernel
private theorem chunk1 : ∀ j : Fin 32, edge (32+j) := by decide +kernel
private theorem chunk2 : ∀ j : Fin 32, edge (64+j) := by decide +kernel
private theorem chunk3 : ∀ j : Fin 32, edge (96+j) := by decide +kernel
private theorem chunk4 : ∀ j : Fin 32, edge (128+j) := by decide +kernel
private theorem chunk5 : ∀ j : Fin 32, edge (160+j) := by decide +kernel
private theorem chunk6 : ∀ j : Fin 32, edge (192+j) := by decide +kernel
private theorem chunk7 : ∀ j : Fin 32, edge (224+j) := by decide +kernel
private theorem chunk8 : ∀ j : Fin 32, edge (256+j) := by decide +kernel
private theorem chunk9 : ∀ j : Fin 32, edge (288+j) := by decide +kernel
private theorem chunk10 : ∀ j : Fin 32, edge (320+j) := by decide +kernel
private theorem chunk11 : ∀ j : Fin 32, edge (352+j) := by decide +kernel
private theorem chunk12 : ∀ j : Fin 32, edge (384+j) := by decide +kernel
private theorem chunk13 : ∀ j : Fin 32, edge (416+j) := by decide +kernel
private theorem chunk14 : ∀ j : Fin 32, edge (448+j) := by decide +kernel
private theorem chunk15 : ∀ j : Fin 32, edge (480+j) := by decide +kernel
private theorem chunk16 : ∀ j : Fin 32, edge (512+j) := by decide +kernel
private theorem chunk17 : ∀ j : Fin 32, edge (544+j) := by decide +kernel
private theorem chunk18 : ∀ j : Fin 32, edge (576+j) := by decide +kernel
private theorem chunk19 : ∀ j : Fin 32, edge (608+j) := by decide +kernel
private theorem chunk20 : ∀ j : Fin 32, edge (640+j) := by decide +kernel
private theorem chunk21 : ∀ j : Fin 32, edge (672+j) := by decide +kernel
private theorem chunk22 : ∀ j : Fin 32, edge (704+j) := by decide +kernel
private theorem chunk23 : ∀ j : Fin 32, edge (736+j) := by decide +kernel
private theorem chunk24 : ∀ j : Fin 32, edge (768+j) := by decide +kernel
private theorem chunk25 : ∀ j : Fin 32, edge (800+j) := by decide +kernel
private theorem chunk26 : ∀ j : Fin 32, edge (832+j) := by decide +kernel
private theorem chunk27 : ∀ j : Fin 32, edge (864+j) := by decide +kernel
private theorem chunk28 : ∀ j : Fin 32, edge (896+j) := by decide +kernel
private theorem chunk29 : ∀ j : Fin 32, edge (928+j) := by decide +kernel
private theorem chunk30 : ∀ j : Fin 32, edge (960+j) := by decide +kernel
private theorem chunk31 : ∀ j : Fin 32, edge (992+j) := by decide +kernel
private theorem chunk32 : ∀ j : Fin 32, edge (1024+j) := by decide +kernel
private theorem chunk33 : ∀ j : Fin 32, edge (1056+j) := by decide +kernel
private theorem chunk34 : ∀ j : Fin 32, edge (1088+j) := by decide +kernel
private theorem chunk35 : ∀ j : Fin 32, edge (1120+j) := by decide +kernel
private theorem chunk36 : ∀ j : Fin 32, edge (1152+j) := by decide +kernel
private theorem chunk37 : ∀ j : Fin 32, edge (1184+j) := by decide +kernel
private theorem chunk38 : ∀ j : Fin 32, edge (1216+j) := by decide +kernel
private theorem chunk39 : ∀ j : Fin 32, edge (1248+j) := by decide +kernel
private theorem chunk40 : ∀ j : Fin 32, edge (1280+j) := by decide +kernel
private theorem chunk41 : ∀ j : Fin 32, edge (1312+j) := by decide +kernel
private theorem chunk42 : ∀ j : Fin 32, edge (1344+j) := by decide +kernel
private theorem chunk43 : ∀ j : Fin 32, edge (1376+j) := by decide +kernel
private theorem chunk44 : ∀ j : Fin 32, edge (1408+j) := by decide +kernel
private theorem chunk45 : ∀ j : Fin 32, edge (1440+j) := by decide +kernel
private theorem chunk46 : ∀ j : Fin 32, edge (1472+j) := by decide +kernel
private theorem chunk47 : ∀ j : Fin 32, edge (1504+j) := by decide +kernel
private theorem chunk48 : ∀ j : Fin 32, edge (1536+j) := by decide +kernel
private theorem chunk49 : ∀ j : Fin 32, edge (1568+j) := by decide +kernel
private theorem chunk50 : ∀ j : Fin 32, edge (1600+j) := by decide +kernel
private theorem chunk51 : ∀ j : Fin 32, edge (1632+j) := by decide +kernel
private theorem chunk52 : ∀ j : Fin 32, edge (1664+j) := by decide +kernel
private theorem chunk53 : ∀ j : Fin 32, edge (1696+j) := by decide +kernel
private theorem chunk54 : ∀ j : Fin 32, edge (1728+j) := by decide +kernel
private theorem chunk55 : ∀ j : Fin 32, edge (1760+j) := by decide +kernel
private theorem chunk56 : ∀ j : Fin 32, edge (1792+j) := by decide +kernel
private theorem chunk57 : ∀ j : Fin 32, edge (1824+j) := by decide +kernel
private theorem chunk58 : ∀ j : Fin 32, edge (1856+j) := by decide +kernel
private theorem chunk59 : ∀ j : Fin 32, edge (1888+j) := by decide +kernel
private theorem chunk60 : ∀ j : Fin 32, edge (1920+j) := by decide +kernel
private theorem chunk61 : ∀ j : Fin 32, edge (1952+j) := by decide +kernel
private theorem chunk62 : ∀ j : Fin 32, edge (1984+j) := by decide +kernel
private theorem chunk63 : ∀ j : Fin 32, edge (2016+j) := by decide +kernel

theorem edge_spec {w : ℕ} (hw : w<2048) : edge w := by
  let f : Fin 32 := ⟨w%32,by omega⟩
  have form : w=32*(w/32)+(f:ℕ) := by dsimp [f]; omega
  have h : w/32<64 := by omega
  interval_cases i : w/32
  · rw [form]; exact chunk0 f
  · rw [form]; exact chunk1 f
  · rw [form]; exact chunk2 f
  · rw [form]; exact chunk3 f
  · rw [form]; exact chunk4 f
  · rw [form]; exact chunk5 f
  · rw [form]; exact chunk6 f
  · rw [form]; exact chunk7 f
  · rw [form]; exact chunk8 f
  · rw [form]; exact chunk9 f
  · rw [form]; exact chunk10 f
  · rw [form]; exact chunk11 f
  · rw [form]; exact chunk12 f
  · rw [form]; exact chunk13 f
  · rw [form]; exact chunk14 f
  · rw [form]; exact chunk15 f
  · rw [form]; exact chunk16 f
  · rw [form]; exact chunk17 f
  · rw [form]; exact chunk18 f
  · rw [form]; exact chunk19 f
  · rw [form]; exact chunk20 f
  · rw [form]; exact chunk21 f
  · rw [form]; exact chunk22 f
  · rw [form]; exact chunk23 f
  · rw [form]; exact chunk24 f
  · rw [form]; exact chunk25 f
  · rw [form]; exact chunk26 f
  · rw [form]; exact chunk27 f
  · rw [form]; exact chunk28 f
  · rw [form]; exact chunk29 f
  · rw [form]; exact chunk30 f
  · rw [form]; exact chunk31 f
  · rw [form]; exact chunk32 f
  · rw [form]; exact chunk33 f
  · rw [form]; exact chunk34 f
  · rw [form]; exact chunk35 f
  · rw [form]; exact chunk36 f
  · rw [form]; exact chunk37 f
  · rw [form]; exact chunk38 f
  · rw [form]; exact chunk39 f
  · rw [form]; exact chunk40 f
  · rw [form]; exact chunk41 f
  · rw [form]; exact chunk42 f
  · rw [form]; exact chunk43 f
  · rw [form]; exact chunk44 f
  · rw [form]; exact chunk45 f
  · rw [form]; exact chunk46 f
  · rw [form]; exact chunk47 f
  · rw [form]; exact chunk48 f
  · rw [form]; exact chunk49 f
  · rw [form]; exact chunk50 f
  · rw [form]; exact chunk51 f
  · rw [form]; exact chunk52 f
  · rw [form]; exact chunk53 f
  · rw [form]; exact chunk54 f
  · rw [form]; exact chunk55 f
  · rw [form]; exact chunk56 f
  · rw [form]; exact chunk57 f
  · rw [form]; exact chunk58 f
  · rw [form]; exact chunk59 f
  · rw [form]; exact chunk60 f
  · rw [form]; exact chunk61 f
  · rw [form]; exact chunk62 f
  · rw [form]; exact chunk63 f

theorem price_nonneg (w : ℕ) : 0 ≤ price w := Int.ofNat_zero_le _

theorem price_cap : ∀ w : Fin 1024, price w ≤ 62873 := by decide +kernel

#print axioms edge_spec
#print axioms price_cap

end Antihydra.MahlerFirstFailure
