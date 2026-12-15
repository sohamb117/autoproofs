import proofs.Antihydra.MahlerOptimalWord

namespace Antihydra.MahlerSeedScores

open MahlerHarmonic MahlerOptimalWord MahlerQuarter MahlerOrbit

/-- The eleven parity digits are determined by the incoming height modulo 2048. -/
def fromHeight : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,h => 1-h%2+2*fromHeight k (3*h/2)

theorem from_orbit (k n : ℕ) : fromHeight k (height n 8)=word k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change 1-height n 8%2+2*fromHeight k (height (n+1) 8) = evenBit n+2*word k (n+1)
    rw [ih]
    rfl

theorem invariant (k h r : ℕ) : fromHeight k (h+2^k*r)=fromHeight k h := by
  induction k generalizing h r with
  | zero => rfl
  | succ k ih =>
    have eq : h+2^(k+1)*r=h+2*(2^k*r) := by rw [pow_succ]; ring
    have half : 3*(h+2^(k+1)*r)/2=3*h/2+2^k*(3*r) := by
      have s : 3*(h+2^(k+1)*r)=3*h+2*(2^k*(3*r)) := by rw [pow_succ]; ring
      rw [s,Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [fromHeight,half,ih,eq,Nat.add_mul_mod_self_left]
    rfl

private def packed : ℕ := 0x8d0a25718e364ce97e58359387a64f0782b616c68d693a157fe046428bbe5e688fab1ea28f184cd4725020369002511c8b9e17d98ff6290a82c835717f6a67068fdb254c8acb3c4a7b4a2aee8c8e461889e311a98f62461282d6355b83bd5e3c900215a18e455326708b21bc8c8655548bae1a338ff82cd08ad930ef80d26d1d8e492cc88dc145ec82ea2ecd889b50db844812f189aa376f7e9d40dc89a868e58f761b728ff9434c6cc12ab38eb2575e8a0013b48f282ca886d5375584eb68cf8dcc1fe98a053e4d7b8c2c9b8d3d45b2890e122f8dfa3bdf880240ab84de59758f481cc18ecc4e7678391fd58f46623e8dd418c18fd5372b8a1528957a116ed18bd128908ed148167bac309086124a228325139b8e9d395c81c14a1b8a82621d8fe4215c8fe450746f0d23098fe454d08a2519e68fbc2c5785d2329281f25fd68f83214b8d4b36f3786d24b98a7349f98b13108f8ff73de18071392b834f5b548fe6176d8e6c56df76bb21368dd859118d541c7f8ff630498cac34947b856a6a8d572a2f8cae429e80872e298a5f548d8723137b8b5332547bf6451185da63f38ee41de8900247956d6124838fb656ad895415398f8c2e0d884e3b3883256c518f441f698852426c78b330128e7749a6873a136b8f1a3d81860f3b2186fc54568ff418678f90521f7a791c488e705af08e811ae58faa321488632bdd7b4172208cc922968e044b977f4a343188154db080c3151c8c153d517f5247388c125f3c8f951f398f95496e737e243d8ff14fc18cd416129000260183a336477e6e63878f51242f8c203ad2773827cf8c054b68898611508f9941fd85013874858e5f10900018378d8353f973a324198b135a978c2a1c0a90002fa28b612d907e4e6de08e952d8b8d8946e1826431b189044f80851814f68bf236077e0a3cef87e167928f5a1a9c8ff1491c69f927978ef05a6b878a14068f0631938663382f8567655a8e9e222f8b753cce7e2129698cbc41a088ab11ca8d84419a85343f25869b5812900b1a828f0b4d2077901ed78f7e5ead8d9d18038ffe35c48aa72d3e7e0e6f908b84258d8f6348de7caf338285474d0683fe15ca8d7537ee82a34ae288d362ef900221fd8fd74cf67045274c9002536f8b9117eb8ff52928855a313c810865038eb023a38d0d3a17742625658ad14eff8b9910b48ffd43b382bf3c61826e59f18ff61a4e8eb557b4760e202f8c935e548d171e94900233398ba331117f64691b8db727198c6a3ea37ffc2ce48abd532d86b312478d5733237b59410388a764c38ebd1cf78ffc4ca16e9e28e38fea554b8ada15988fdd2acb89f33c1a824368f18e4b1e6d89f640e17b712cbb8e0845db86cb12ee8eb539af82f73e648891576090021b6c8f7750c27b821cd58d4160308f291a148f4e3512890a30bc786772d88d3426cf8eca4c617eba3741875c50a781a7179b8df83bd6803d431a8a925ba48fe21e3f8f7d4e6e72c921728ff950918c9116768fe326b1832034e38090689d8fba26aa8bd53e137a0928848c5848058a2011848f3c47ff81c6370984be5daf8ffc16668de0529972ef23038d2256fd8be01b308fe52e568a2b328981ed6c9b8de42a4e8e6942c68499305e8854527e849c13888a6d36de7efe42b68a6a685e8fc01c808ffd45306b3e2c2f8e885908894413808f882e2d883d36c584976a628d5a21238b25401e7d8c2a238d0a428e894e12058e803da7872b428485d55b1f8fb61de28ee6501478a91f6e8e7b63e08e7918748ff438e0895b2a067b5c6e508c032a018e7c44e47c15322986fd4bb3837d143f8f1738c980b047618b3a5f5f8fc720f18fec52166f8a24598fff54428b41185c8f9229e1874d34338304617b8f4c228f8d7338a7771b2447892a4b898a6a102e8ff23fb07f583ae882f65cfe8fca184a8e8a5651772d20cc8e605abb8e0d1d9e900031e08c20363e7cc76bf78cda2ba88d7f447f824d2da68a205635888512898c002fae7c5d46fa86c7613a8f551f139000493c6de025dc8f92561f8a8514fc8f572b88877a3aa2842c6dd88f011f03899a444c7ad32d7d8e4b46d1878313388f8b3a8e85203ce587dd55fe8fff19508fd153c479331a948eed5c9a8e221a918f8633b387912d5f791371a58c4023e28d9748ff811b35da88ea4f4c811e15da8cb73cb97e2f48f28cb560e28f61206e8fa44afc75cd221390074d128cff15d09001258d854637f97f9b65268fa625868c4f3c95796627578ae048d188c410bb900143db840737e2853c60b6900216cd8da955a0741b23a98bc457d18d0c1bb28ff62f1c8abd2f1a7f7c6f608e392f158d1048ad8154312889ce512086a113d78acb33467cdd3ebb88b964e58f1b1b9d8fda46246a7c29028f6459dd88e314b18eb92ef3857839e9865966f58e4321c38ba93e9a7e8328ef8ba9410287dc111b8e113e8e86bb40f9864c59bc8fea1b828f734ebb76391ced8fe860538d26169d8ffb377389f72ac17bff71098ae226ed8f264a6a7ea232f7863a4c7e859b14968e03352081934c76899f648f8ff923458fb54e9072ab2504900250b48bc417a28fe128ae846332d78221624d8f2c23348c8a3983766f26c38b854c548af811089002409a81b03bca80995b9b8fe218bd8f30595d74af1e358d2e5b908c931e31900232af8bd632ac7d656aac8d4328818bd940757ede2a698b7254d485cc121d8c5334c77a1942de8739665f8e661e1a90024a02710e268c8ff7528b8b12165d8fbe2a4e89373de283526a838edb1c898a3242bc7bda2c3b8d17453985e512108f2d391c84a53dca884a56d3900219c98f3d52657a431df78dd25d6e8ee218878e84348588412e2377f374438cb3248b8e754dfa7d9236b18839501c8367163d8d0538ee7f2244fc8b495d4d8fc41f6c8f444bc5715b2108900152338c0217478ffe28178213368f802f65f48fc626358b393d7a7a7529f48cf74760896611f68fab44cd83863441830c5f568fff16238e83543f718220e78c19566f8b4519908fed2bd08a662fe280106e208e072bc88e0844a7839a2dc7892651f2839d13548a2d38927dd93fa3892169f18f971c228fee448e6dc029ba8f045643898414218f522dab87683878859067c18e121f1d8a7c3f827c5c2b9c8d9e446e888912868e543d0e877441e684345a918efa1c068e954f8a775820a58ef761268e1a195e8f8f384e899a298a7aef6fcf8b6a279f8f0346cd7ad92f8486b0491b827314078e473a85810b49138a0261058ff222338fd24f5f6e1023e88ff255ea8a9a19458fd32b59866d33a782aa60ef8f5f20788cf835d4778d259f89f34b038aa310648ffe3f158128380683fe5c708fd517ff8e2d57fa75d4220d8d795a2d8da21bc890042f3e8d03337c7c5d6b738d0529388d064161813d2f318adc55a887b413168bc731427b2443ce867962dd8f151eaf900248b96c6125688ffb57c989d215b88faa2d0888d53c6583d66b4a8f18203788d943ac798f2f078ecb48a086a513d48f663c51857139f68660533d8ff219018fae533779a01b958e175c0c8eba1b918fef310387d82cdd7a6473158c6f23728e464a8b8007331a88a44ca0800b159a8c823e847e9145f08ba15e218fb220068f744a77746d235d8ffb4ead8c7a1698900226ec844e37677da0649c8f7623508bbc39a8781a28c18b934a5d890611108fdf433b845b399a862f602a8ffa17a38d33551372b324fd8b8a597b8c881cc5900230ae8bc92e967f196ee18ecd2c888dd3459a831732c4898c4e6c85b814808b7f34eb7d423e21887266828f7e19f78fe3481168f328888f3f5b87881714778f33308486fa39558609666c8e63230a8b093ba07d5a2a618c5142dd882211808d21405f85d43df1873556f68ff71b2c8f384c1176ac1e108f335fc78de61770900234a88b172c3d7d3e708c8b1926778f3b47c47d79349b84a04e1784a6154b8dd536cc835549d8895c61d78ffd22d78fc14e07713d26608ffd52568b2618828fe92a1f85f9302d804763ef8ee524848cb73b427512264d8a544dec8bfe108490014274820b3d9181b558d58ffe19aa8eea58cf75251f628cfc5d398d681f5e8ffe34508b3932227e9a680d8dff28088cc53fd980b42be38b3752158748129f8cf2320f7a84423f881863ae8ef11c3a8ff24b936f9a27f18ff254318a68161a8fca2bc889773d49818a69fd8e891da8897a3fa97a9d2dbe8daa4723863312918e5f3ad983a63f99891c587c90001ac18f984fac7c521c198da35f168efb19728f00362f898a2fb0794b73cb8d8325e48e924b547f7a386486c351bd825c170c8d9a3aaa80f4445b8b0d5cc08fcf1d7b8f584d5c73ba224a90004f7c8c3317018ff1279f83cf33ca814f678e8f9f27988b6e3f48792f29798be949128a95113f8eed46b6827c35e984145c938ff216f08e24518171fc22288cbb58188c421a868fd32d5189b1317781316b948d9b2b498e2a440683f02f5287c25397854013f38ae935c07fbc417989ea674e8fa51d3e900146766c412b318e3157ec88c1131a8f652f3587b035a783eb69568da720518ab541577cc22b1d8ca243cd89cc11b78ed43edb869543c485315c3b8f6e1d208f17512a79851ea48ecf62ca8e3b17de8ff73a0788d92b007c356d4e8c63290a8eb646297ce2311787944aa7842914b38ec737a57ff748908ac060798fdb20208ff750ff7083253d8ff753298ad318f68faf2adb86b9354e83b562938f2121b68dbf37837636236789b14c9789f210508fe840e9801439bf82405e198fb218e48ec25536780f1ffc8e065bd78dc71cdd8ffb30d08c7e35217d996cfd8c802aac8d2f433d81982ca3899c575187fb12e58c6e30bb7d2945b3875f62528f2b1fdf8ffa4a456edd26c78f4855048a0f14858f7c2c878809397a84d66cd48ece1e3c891a459079fc2e838df1481a881112d78fd23bba847b3bb7874854e38ff819f28fbb54de78551b3e8e9b5db58e6219eb8f3b329d86ff2e6479f570ac8bde24c48de14a06806434be89724e3981d4165f8d1e3b8b7d6847dd8c4a5fc98f8521418fbe4c0974e322ee8fc34e248d5115518ffd24a784a2391d7ed366398f8724a18cac3b677889266b8b5949d8883c10f28ff6451e835a36c0849461cf9002175b8df156bb750722cc8c3458ed8cb51b058ffe2e158b2c30258041705d8e782e0d8d6247868209301a8a50500a860714468b44345e7c103ff1894365f98f461af18fc6476c6b7f29f88fad58c1885c152a8eed2ffe86163b1286f468058e0120ee8c0d3d677f4427fc8c1a3fc9874c115d8db43fc386223fc085ac58a08fa41c348f4d4da975511dae8fa2616c8d7717288ff236538a6e2bbd7cd572028a7027db8ef749617ddd31e485994b7084f9150d8e5d363d82494b688a23637a8fef24258f994fa471b725eb900051cb8c2717128fce27bd850931c4816663648efe22588c2c385e758827b18b0e4d638b6410cf900041d580fa3a9e81585a7f8ff1195a8f025a7a73c11efc8d915cac8cec1d6d8fff319c8c3833c27e3469a18d9229768c3b41b07f9d2b648be653ba866811cc8cbe33af793f441e87cf654d8ea11d578fff4b0d701727798fff53a48b7d16e68fa3295688b33f17829e6b8c8ea51d478aa7417f7ca92b3d8d7a43f6854512658ede37f783fc3c9987b855b78ffe1a6d8f65514d7b181d358e2e5e898eac19228ed7336d88c82f2a77097531

def upper (r : ℕ) : ℤ := (((packed >>> (16*r))%65536:ℕ):ℤ)-20000

set_option Elab.async true
set_option maxRecDepth 16384
set_option maxHeartbeats 0
private theorem run0 : ∀ i : Fin 16, upper (0+i)=score (fromHeight 11 (0+i)) := by decide +kernel
private theorem run1 : ∀ i : Fin 16, upper (16+i)=score (fromHeight 11 (16+i)) := by decide +kernel
private theorem run2 : ∀ i : Fin 16, upper (32+i)=score (fromHeight 11 (32+i)) := by decide +kernel
private theorem run3 : ∀ i : Fin 16, upper (48+i)=score (fromHeight 11 (48+i)) := by decide +kernel
private theorem run4 : ∀ i : Fin 16, upper (64+i)=score (fromHeight 11 (64+i)) := by decide +kernel
private theorem run5 : ∀ i : Fin 16, upper (80+i)=score (fromHeight 11 (80+i)) := by decide +kernel
private theorem run6 : ∀ i : Fin 16, upper (96+i)=score (fromHeight 11 (96+i)) := by decide +kernel
private theorem run7 : ∀ i : Fin 16, upper (112+i)=score (fromHeight 11 (112+i)) := by decide +kernel
private theorem run8 : ∀ i : Fin 16, upper (128+i)=score (fromHeight 11 (128+i)) := by decide +kernel
private theorem run9 : ∀ i : Fin 16, upper (144+i)=score (fromHeight 11 (144+i)) := by decide +kernel
private theorem run10 : ∀ i : Fin 16, upper (160+i)=score (fromHeight 11 (160+i)) := by decide +kernel
private theorem run11 : ∀ i : Fin 16, upper (176+i)=score (fromHeight 11 (176+i)) := by decide +kernel
private theorem run12 : ∀ i : Fin 16, upper (192+i)=score (fromHeight 11 (192+i)) := by decide +kernel
private theorem run13 : ∀ i : Fin 16, upper (208+i)=score (fromHeight 11 (208+i)) := by decide +kernel
private theorem run14 : ∀ i : Fin 16, upper (224+i)=score (fromHeight 11 (224+i)) := by decide +kernel
private theorem run15 : ∀ i : Fin 16, upper (240+i)=score (fromHeight 11 (240+i)) := by decide +kernel
private theorem run16 : ∀ i : Fin 16, upper (256+i)=score (fromHeight 11 (256+i)) := by decide +kernel
private theorem run17 : ∀ i : Fin 16, upper (272+i)=score (fromHeight 11 (272+i)) := by decide +kernel
private theorem run18 : ∀ i : Fin 16, upper (288+i)=score (fromHeight 11 (288+i)) := by decide +kernel
private theorem run19 : ∀ i : Fin 16, upper (304+i)=score (fromHeight 11 (304+i)) := by decide +kernel
private theorem run20 : ∀ i : Fin 16, upper (320+i)=score (fromHeight 11 (320+i)) := by decide +kernel
private theorem run21 : ∀ i : Fin 16, upper (336+i)=score (fromHeight 11 (336+i)) := by decide +kernel
private theorem run22 : ∀ i : Fin 16, upper (352+i)=score (fromHeight 11 (352+i)) := by decide +kernel
private theorem run23 : ∀ i : Fin 16, upper (368+i)=score (fromHeight 11 (368+i)) := by decide +kernel
private theorem run24 : ∀ i : Fin 16, upper (384+i)=score (fromHeight 11 (384+i)) := by decide +kernel
private theorem run25 : ∀ i : Fin 16, upper (400+i)=score (fromHeight 11 (400+i)) := by decide +kernel
private theorem run26 : ∀ i : Fin 16, upper (416+i)=score (fromHeight 11 (416+i)) := by decide +kernel
private theorem run27 : ∀ i : Fin 16, upper (432+i)=score (fromHeight 11 (432+i)) := by decide +kernel
private theorem run28 : ∀ i : Fin 16, upper (448+i)=score (fromHeight 11 (448+i)) := by decide +kernel
private theorem run29 : ∀ i : Fin 16, upper (464+i)=score (fromHeight 11 (464+i)) := by decide +kernel
private theorem run30 : ∀ i : Fin 16, upper (480+i)=score (fromHeight 11 (480+i)) := by decide +kernel
private theorem run31 : ∀ i : Fin 16, upper (496+i)=score (fromHeight 11 (496+i)) := by decide +kernel
private theorem run32 : ∀ i : Fin 16, upper (512+i)=score (fromHeight 11 (512+i)) := by decide +kernel
private theorem run33 : ∀ i : Fin 16, upper (528+i)=score (fromHeight 11 (528+i)) := by decide +kernel
private theorem run34 : ∀ i : Fin 16, upper (544+i)=score (fromHeight 11 (544+i)) := by decide +kernel
private theorem run35 : ∀ i : Fin 16, upper (560+i)=score (fromHeight 11 (560+i)) := by decide +kernel
private theorem run36 : ∀ i : Fin 16, upper (576+i)=score (fromHeight 11 (576+i)) := by decide +kernel
private theorem run37 : ∀ i : Fin 16, upper (592+i)=score (fromHeight 11 (592+i)) := by decide +kernel
private theorem run38 : ∀ i : Fin 16, upper (608+i)=score (fromHeight 11 (608+i)) := by decide +kernel
private theorem run39 : ∀ i : Fin 16, upper (624+i)=score (fromHeight 11 (624+i)) := by decide +kernel
private theorem run40 : ∀ i : Fin 16, upper (640+i)=score (fromHeight 11 (640+i)) := by decide +kernel
private theorem run41 : ∀ i : Fin 16, upper (656+i)=score (fromHeight 11 (656+i)) := by decide +kernel
private theorem run42 : ∀ i : Fin 16, upper (672+i)=score (fromHeight 11 (672+i)) := by decide +kernel
private theorem run43 : ∀ i : Fin 16, upper (688+i)=score (fromHeight 11 (688+i)) := by decide +kernel
private theorem run44 : ∀ i : Fin 16, upper (704+i)=score (fromHeight 11 (704+i)) := by decide +kernel
private theorem run45 : ∀ i : Fin 16, upper (720+i)=score (fromHeight 11 (720+i)) := by decide +kernel
private theorem run46 : ∀ i : Fin 16, upper (736+i)=score (fromHeight 11 (736+i)) := by decide +kernel
private theorem run47 : ∀ i : Fin 16, upper (752+i)=score (fromHeight 11 (752+i)) := by decide +kernel
private theorem run48 : ∀ i : Fin 16, upper (768+i)=score (fromHeight 11 (768+i)) := by decide +kernel
private theorem run49 : ∀ i : Fin 16, upper (784+i)=score (fromHeight 11 (784+i)) := by decide +kernel
private theorem run50 : ∀ i : Fin 16, upper (800+i)=score (fromHeight 11 (800+i)) := by decide +kernel
private theorem run51 : ∀ i : Fin 16, upper (816+i)=score (fromHeight 11 (816+i)) := by decide +kernel
private theorem run52 : ∀ i : Fin 16, upper (832+i)=score (fromHeight 11 (832+i)) := by decide +kernel
private theorem run53 : ∀ i : Fin 16, upper (848+i)=score (fromHeight 11 (848+i)) := by decide +kernel
private theorem run54 : ∀ i : Fin 16, upper (864+i)=score (fromHeight 11 (864+i)) := by decide +kernel
private theorem run55 : ∀ i : Fin 16, upper (880+i)=score (fromHeight 11 (880+i)) := by decide +kernel
private theorem run56 : ∀ i : Fin 16, upper (896+i)=score (fromHeight 11 (896+i)) := by decide +kernel
private theorem run57 : ∀ i : Fin 16, upper (912+i)=score (fromHeight 11 (912+i)) := by decide +kernel
private theorem run58 : ∀ i : Fin 16, upper (928+i)=score (fromHeight 11 (928+i)) := by decide +kernel
private theorem run59 : ∀ i : Fin 16, upper (944+i)=score (fromHeight 11 (944+i)) := by decide +kernel
private theorem run60 : ∀ i : Fin 16, upper (960+i)=score (fromHeight 11 (960+i)) := by decide +kernel
private theorem run61 : ∀ i : Fin 16, upper (976+i)=score (fromHeight 11 (976+i)) := by decide +kernel
private theorem run62 : ∀ i : Fin 16, upper (992+i)=score (fromHeight 11 (992+i)) := by decide +kernel
private theorem run63 : ∀ i : Fin 16, upper (1008+i)=score (fromHeight 11 (1008+i)) := by decide +kernel
private theorem run64 : ∀ i : Fin 16, upper (1024+i)=score (fromHeight 11 (1024+i)) := by decide +kernel
private theorem run65 : ∀ i : Fin 16, upper (1040+i)=score (fromHeight 11 (1040+i)) := by decide +kernel
private theorem run66 : ∀ i : Fin 16, upper (1056+i)=score (fromHeight 11 (1056+i)) := by decide +kernel
private theorem run67 : ∀ i : Fin 16, upper (1072+i)=score (fromHeight 11 (1072+i)) := by decide +kernel
private theorem run68 : ∀ i : Fin 16, upper (1088+i)=score (fromHeight 11 (1088+i)) := by decide +kernel
private theorem run69 : ∀ i : Fin 16, upper (1104+i)=score (fromHeight 11 (1104+i)) := by decide +kernel
private theorem run70 : ∀ i : Fin 16, upper (1120+i)=score (fromHeight 11 (1120+i)) := by decide +kernel
private theorem run71 : ∀ i : Fin 16, upper (1136+i)=score (fromHeight 11 (1136+i)) := by decide +kernel
private theorem run72 : ∀ i : Fin 16, upper (1152+i)=score (fromHeight 11 (1152+i)) := by decide +kernel
private theorem run73 : ∀ i : Fin 16, upper (1168+i)=score (fromHeight 11 (1168+i)) := by decide +kernel
private theorem run74 : ∀ i : Fin 16, upper (1184+i)=score (fromHeight 11 (1184+i)) := by decide +kernel
private theorem run75 : ∀ i : Fin 16, upper (1200+i)=score (fromHeight 11 (1200+i)) := by decide +kernel
private theorem run76 : ∀ i : Fin 16, upper (1216+i)=score (fromHeight 11 (1216+i)) := by decide +kernel
private theorem run77 : ∀ i : Fin 16, upper (1232+i)=score (fromHeight 11 (1232+i)) := by decide +kernel
private theorem run78 : ∀ i : Fin 16, upper (1248+i)=score (fromHeight 11 (1248+i)) := by decide +kernel
private theorem run79 : ∀ i : Fin 16, upper (1264+i)=score (fromHeight 11 (1264+i)) := by decide +kernel
private theorem run80 : ∀ i : Fin 16, upper (1280+i)=score (fromHeight 11 (1280+i)) := by decide +kernel
private theorem run81 : ∀ i : Fin 16, upper (1296+i)=score (fromHeight 11 (1296+i)) := by decide +kernel
private theorem run82 : ∀ i : Fin 16, upper (1312+i)=score (fromHeight 11 (1312+i)) := by decide +kernel
private theorem run83 : ∀ i : Fin 16, upper (1328+i)=score (fromHeight 11 (1328+i)) := by decide +kernel
private theorem run84 : ∀ i : Fin 16, upper (1344+i)=score (fromHeight 11 (1344+i)) := by decide +kernel
private theorem run85 : ∀ i : Fin 16, upper (1360+i)=score (fromHeight 11 (1360+i)) := by decide +kernel
private theorem run86 : ∀ i : Fin 16, upper (1376+i)=score (fromHeight 11 (1376+i)) := by decide +kernel
private theorem run87 : ∀ i : Fin 16, upper (1392+i)=score (fromHeight 11 (1392+i)) := by decide +kernel
private theorem run88 : ∀ i : Fin 16, upper (1408+i)=score (fromHeight 11 (1408+i)) := by decide +kernel
private theorem run89 : ∀ i : Fin 16, upper (1424+i)=score (fromHeight 11 (1424+i)) := by decide +kernel
private theorem run90 : ∀ i : Fin 16, upper (1440+i)=score (fromHeight 11 (1440+i)) := by decide +kernel
private theorem run91 : ∀ i : Fin 16, upper (1456+i)=score (fromHeight 11 (1456+i)) := by decide +kernel
private theorem run92 : ∀ i : Fin 16, upper (1472+i)=score (fromHeight 11 (1472+i)) := by decide +kernel
private theorem run93 : ∀ i : Fin 16, upper (1488+i)=score (fromHeight 11 (1488+i)) := by decide +kernel
private theorem run94 : ∀ i : Fin 16, upper (1504+i)=score (fromHeight 11 (1504+i)) := by decide +kernel
private theorem run95 : ∀ i : Fin 16, upper (1520+i)=score (fromHeight 11 (1520+i)) := by decide +kernel
private theorem run96 : ∀ i : Fin 16, upper (1536+i)=score (fromHeight 11 (1536+i)) := by decide +kernel
private theorem run97 : ∀ i : Fin 16, upper (1552+i)=score (fromHeight 11 (1552+i)) := by decide +kernel
private theorem run98 : ∀ i : Fin 16, upper (1568+i)=score (fromHeight 11 (1568+i)) := by decide +kernel
private theorem run99 : ∀ i : Fin 16, upper (1584+i)=score (fromHeight 11 (1584+i)) := by decide +kernel
private theorem run100 : ∀ i : Fin 16, upper (1600+i)=score (fromHeight 11 (1600+i)) := by decide +kernel
private theorem run101 : ∀ i : Fin 16, upper (1616+i)=score (fromHeight 11 (1616+i)) := by decide +kernel
private theorem run102 : ∀ i : Fin 16, upper (1632+i)=score (fromHeight 11 (1632+i)) := by decide +kernel
private theorem run103 : ∀ i : Fin 16, upper (1648+i)=score (fromHeight 11 (1648+i)) := by decide +kernel
private theorem run104 : ∀ i : Fin 16, upper (1664+i)=score (fromHeight 11 (1664+i)) := by decide +kernel
private theorem run105 : ∀ i : Fin 16, upper (1680+i)=score (fromHeight 11 (1680+i)) := by decide +kernel
private theorem run106 : ∀ i : Fin 16, upper (1696+i)=score (fromHeight 11 (1696+i)) := by decide +kernel
private theorem run107 : ∀ i : Fin 16, upper (1712+i)=score (fromHeight 11 (1712+i)) := by decide +kernel
private theorem run108 : ∀ i : Fin 16, upper (1728+i)=score (fromHeight 11 (1728+i)) := by decide +kernel
private theorem run109 : ∀ i : Fin 16, upper (1744+i)=score (fromHeight 11 (1744+i)) := by decide +kernel
private theorem run110 : ∀ i : Fin 16, upper (1760+i)=score (fromHeight 11 (1760+i)) := by decide +kernel
private theorem run111 : ∀ i : Fin 16, upper (1776+i)=score (fromHeight 11 (1776+i)) := by decide +kernel
private theorem run112 : ∀ i : Fin 16, upper (1792+i)=score (fromHeight 11 (1792+i)) := by decide +kernel
private theorem run113 : ∀ i : Fin 16, upper (1808+i)=score (fromHeight 11 (1808+i)) := by decide +kernel
private theorem run114 : ∀ i : Fin 16, upper (1824+i)=score (fromHeight 11 (1824+i)) := by decide +kernel
private theorem run115 : ∀ i : Fin 16, upper (1840+i)=score (fromHeight 11 (1840+i)) := by decide +kernel
private theorem run116 : ∀ i : Fin 16, upper (1856+i)=score (fromHeight 11 (1856+i)) := by decide +kernel
private theorem run117 : ∀ i : Fin 16, upper (1872+i)=score (fromHeight 11 (1872+i)) := by decide +kernel
private theorem run118 : ∀ i : Fin 16, upper (1888+i)=score (fromHeight 11 (1888+i)) := by decide +kernel
private theorem run119 : ∀ i : Fin 16, upper (1904+i)=score (fromHeight 11 (1904+i)) := by decide +kernel
private theorem run120 : ∀ i : Fin 16, upper (1920+i)=score (fromHeight 11 (1920+i)) := by decide +kernel
private theorem run121 : ∀ i : Fin 16, upper (1936+i)=score (fromHeight 11 (1936+i)) := by decide +kernel
private theorem run122 : ∀ i : Fin 16, upper (1952+i)=score (fromHeight 11 (1952+i)) := by decide +kernel
private theorem run123 : ∀ i : Fin 16, upper (1968+i)=score (fromHeight 11 (1968+i)) := by decide +kernel
private theorem run124 : ∀ i : Fin 16, upper (1984+i)=score (fromHeight 11 (1984+i)) := by decide +kernel
private theorem run125 : ∀ i : Fin 16, upper (2000+i)=score (fromHeight 11 (2000+i)) := by decide +kernel
private theorem run126 : ∀ i : Fin 16, upper (2016+i)=score (fromHeight 11 (2016+i)) := by decide +kernel
private theorem run127 : ∀ i : Fin 16, upper (2032+i)=score (fromHeight 11 (2032+i)) := by decide +kernel

theorem upper_spec (h : ℕ) : upper (h%2048) = score (fromHeight 11 h) := by
  have red := invariant 11 (h%2048) (h/2048)
  change fromHeight 11 (h%2048+2048*(h/2048))=_ at red
  rw [Nat.mod_add_div] at red
  rw [red]
  let x := h%2048
  change upper x=score (fromHeight 11 x)
  let i : Fin 16 := ⟨x%16,by omega⟩
  have bx : x < 2048 := Nat.mod_lt _ (by decide)
  have d : x/16 < 128 := by omega
  have form : x=16*(x/16)+i.val := by dsimp [i]; omega
  conv => lhs; rw [form]
  conv => rhs; rw [form]
  interval_cases v : x/16 <;> simp only [Nat.reduceMul,Nat.zero_add]
  · simpa only [Nat.zero_add] using run0 i
  · simpa only [Nat.zero_add] using run1 i
  · simpa only [Nat.zero_add] using run2 i
  · simpa only [Nat.zero_add] using run3 i
  · simpa only [Nat.zero_add] using run4 i
  · simpa only [Nat.zero_add] using run5 i
  · simpa only [Nat.zero_add] using run6 i
  · simpa only [Nat.zero_add] using run7 i
  · simpa only [Nat.zero_add] using run8 i
  · simpa only [Nat.zero_add] using run9 i
  · simpa only [Nat.zero_add] using run10 i
  · simpa only [Nat.zero_add] using run11 i
  · simpa only [Nat.zero_add] using run12 i
  · simpa only [Nat.zero_add] using run13 i
  · simpa only [Nat.zero_add] using run14 i
  · simpa only [Nat.zero_add] using run15 i
  · simpa only [Nat.zero_add] using run16 i
  · simpa only [Nat.zero_add] using run17 i
  · simpa only [Nat.zero_add] using run18 i
  · simpa only [Nat.zero_add] using run19 i
  · simpa only [Nat.zero_add] using run20 i
  · simpa only [Nat.zero_add] using run21 i
  · simpa only [Nat.zero_add] using run22 i
  · simpa only [Nat.zero_add] using run23 i
  · simpa only [Nat.zero_add] using run24 i
  · simpa only [Nat.zero_add] using run25 i
  · simpa only [Nat.zero_add] using run26 i
  · simpa only [Nat.zero_add] using run27 i
  · simpa only [Nat.zero_add] using run28 i
  · simpa only [Nat.zero_add] using run29 i
  · simpa only [Nat.zero_add] using run30 i
  · simpa only [Nat.zero_add] using run31 i
  · simpa only [Nat.zero_add] using run32 i
  · simpa only [Nat.zero_add] using run33 i
  · simpa only [Nat.zero_add] using run34 i
  · simpa only [Nat.zero_add] using run35 i
  · simpa only [Nat.zero_add] using run36 i
  · simpa only [Nat.zero_add] using run37 i
  · simpa only [Nat.zero_add] using run38 i
  · simpa only [Nat.zero_add] using run39 i
  · simpa only [Nat.zero_add] using run40 i
  · simpa only [Nat.zero_add] using run41 i
  · simpa only [Nat.zero_add] using run42 i
  · simpa only [Nat.zero_add] using run43 i
  · simpa only [Nat.zero_add] using run44 i
  · simpa only [Nat.zero_add] using run45 i
  · simpa only [Nat.zero_add] using run46 i
  · simpa only [Nat.zero_add] using run47 i
  · simpa only [Nat.zero_add] using run48 i
  · simpa only [Nat.zero_add] using run49 i
  · simpa only [Nat.zero_add] using run50 i
  · simpa only [Nat.zero_add] using run51 i
  · simpa only [Nat.zero_add] using run52 i
  · simpa only [Nat.zero_add] using run53 i
  · simpa only [Nat.zero_add] using run54 i
  · simpa only [Nat.zero_add] using run55 i
  · simpa only [Nat.zero_add] using run56 i
  · simpa only [Nat.zero_add] using run57 i
  · simpa only [Nat.zero_add] using run58 i
  · simpa only [Nat.zero_add] using run59 i
  · simpa only [Nat.zero_add] using run60 i
  · simpa only [Nat.zero_add] using run61 i
  · simpa only [Nat.zero_add] using run62 i
  · simpa only [Nat.zero_add] using run63 i
  · simpa only [Nat.zero_add] using run64 i
  · simpa only [Nat.zero_add] using run65 i
  · simpa only [Nat.zero_add] using run66 i
  · simpa only [Nat.zero_add] using run67 i
  · simpa only [Nat.zero_add] using run68 i
  · simpa only [Nat.zero_add] using run69 i
  · simpa only [Nat.zero_add] using run70 i
  · simpa only [Nat.zero_add] using run71 i
  · simpa only [Nat.zero_add] using run72 i
  · simpa only [Nat.zero_add] using run73 i
  · simpa only [Nat.zero_add] using run74 i
  · simpa only [Nat.zero_add] using run75 i
  · simpa only [Nat.zero_add] using run76 i
  · simpa only [Nat.zero_add] using run77 i
  · simpa only [Nat.zero_add] using run78 i
  · simpa only [Nat.zero_add] using run79 i
  · simpa only [Nat.zero_add] using run80 i
  · simpa only [Nat.zero_add] using run81 i
  · simpa only [Nat.zero_add] using run82 i
  · simpa only [Nat.zero_add] using run83 i
  · simpa only [Nat.zero_add] using run84 i
  · simpa only [Nat.zero_add] using run85 i
  · simpa only [Nat.zero_add] using run86 i
  · simpa only [Nat.zero_add] using run87 i
  · simpa only [Nat.zero_add] using run88 i
  · simpa only [Nat.zero_add] using run89 i
  · simpa only [Nat.zero_add] using run90 i
  · simpa only [Nat.zero_add] using run91 i
  · simpa only [Nat.zero_add] using run92 i
  · simpa only [Nat.zero_add] using run93 i
  · simpa only [Nat.zero_add] using run94 i
  · simpa only [Nat.zero_add] using run95 i
  · simpa only [Nat.zero_add] using run96 i
  · simpa only [Nat.zero_add] using run97 i
  · simpa only [Nat.zero_add] using run98 i
  · simpa only [Nat.zero_add] using run99 i
  · simpa only [Nat.zero_add] using run100 i
  · simpa only [Nat.zero_add] using run101 i
  · simpa only [Nat.zero_add] using run102 i
  · simpa only [Nat.zero_add] using run103 i
  · simpa only [Nat.zero_add] using run104 i
  · simpa only [Nat.zero_add] using run105 i
  · simpa only [Nat.zero_add] using run106 i
  · simpa only [Nat.zero_add] using run107 i
  · simpa only [Nat.zero_add] using run108 i
  · simpa only [Nat.zero_add] using run109 i
  · simpa only [Nat.zero_add] using run110 i
  · simpa only [Nat.zero_add] using run111 i
  · simpa only [Nat.zero_add] using run112 i
  · simpa only [Nat.zero_add] using run113 i
  · simpa only [Nat.zero_add] using run114 i
  · simpa only [Nat.zero_add] using run115 i
  · simpa only [Nat.zero_add] using run116 i
  · simpa only [Nat.zero_add] using run117 i
  · simpa only [Nat.zero_add] using run118 i
  · simpa only [Nat.zero_add] using run119 i
  · simpa only [Nat.zero_add] using run120 i
  · simpa only [Nat.zero_add] using run121 i
  · simpa only [Nat.zero_add] using run122 i
  · simpa only [Nat.zero_add] using run123 i
  · simpa only [Nat.zero_add] using run124 i
  · simpa only [Nat.zero_add] using run125 i
  · simpa only [Nat.zero_add] using run126 i
  · simpa only [Nat.zero_add] using run127 i

#print axioms upper_spec

end Antihydra.MahlerSeedScores
