import proofs.Antihydra.MahlerSeedScores

namespace Antihydra.MahlerMarginalTables

/-- Centers and integer amplitudes price each pair of height residues differing
    in exactly their highest bit. All prices use the units of the 11-bit score. -/

def center : ℕ → ℤ
  | 5 => 5348
  | 6 => 5121
  | 7 => 5027
  | _ => 0

def maxPotential : ℕ → ℕ
  | 5 => 62886
  | 6 => 71607
  | 7 => 79129
  | _ => 0

def seedPotential : ℕ → ℤ
  | 5 => 58156
  | 6 => 68805
  | 7 => 78097
  | _ => 0

def osc : ℕ → ℕ
  | 5 => 6650
  | 6 => 7085
  | 7 => 7144
  | _ => 0

private def signed5 : Array ℤ := #[
  4654, 6512, -1451, 4668, 6169, -6482, -6650, 3180, -4324, -4980, 5956, 3598, -1718, 1168, 3990, 6650]

private def packed5 : ℕ := 0x3702ae2611886eab85e02b379c7a00e5675bdd1cb6c9c5cc0a05dc0bb4841fd8c7db2fbb2bf290edcec18655a2e70ca42ce5df509d9d5e0b7a4be255aabb75e00194cbf22fd8ae5612e76e6895fb930b988a1ce8ad53fd1b048a84ec4885ac837d2807eac8312e0629a091912f1dc65a92e6388a00e5c6510a1e464bafebfcd5484b6d140194ce4334d92febd1c1ee8425d4231d087c3ce4ff5a511bc409312c0955ef8ba2d017cccacb30acab1c503ecea2969ef30938974ae3c354509c600ca32bea2576db7b000a50cd7b353dac9353212e76b5eae311d08e0ee87855279b55ca082c24057a8b9f340a0ec7642b9a2b46513c8ee736070aded497f4e4184d241ded8aa92bfc8552db61800000cf8d395caf0d9158ee9015e2c326647854e86f5b929c0b4a250c16c5c5e3c4441b3ec8882ef2accb907d0eced6812aeff8aabce3f252a79de6cc0b4bdbb58beb73140510cb2c310faccd1217ee68b60b12fb2880a2e71952dc9a5f8ae80c3235cfa3829c07ecc8082f27aa07d1760f436615e2e2b0901ee45a4e041ef58aebabf30539db73e80000ce5f36c7af6f922b0e8ca5d9231d74824ee30e57349bd9c9788c0196154bafb00e28ca1431d62bf75005ae9e6693eaf3989d1ae36f53c39cc7cc3e0be1856203844c06ecce20325fac7c13cbee7135eca3202c9372e6f557719bbd4a646c2dd58ff38760100ccb062c62aa2610d0eef3d5fcb2dae893fae4d94c281e9c0aa40bfa05635b68d00000cff537dfad86519d8e9ea5e0932ff87c7ae6c85dce1c71099e4c2765e943bb1c21f0c8653002ac5690caeeb4b63d92ee1ca186e7474f449d170b406bea75a1ab79080000cc16312dad9b928fee65d5fc9306b886d4e6b554e31ac38aa1cc3b35a39384c80c00c8fb2d60a9e091d7af18164272ee0086b4e35b4fae9ee64b656bea9544db6bd00010cecc3390b05bd1d66e8625d6332a107e9ce66a58f91c4209586bfb95f79397d4144ecaf53114aac010586eae96bccaff149928e151562e9c644cd74bd74577337e140caecda133f32d5cd2c8ae7455ebdb0a688adce9a655f71b1209dbac3e458beb94380edac8fd2c5d2aba511baeda9614badd8499cce4354d8c1da5cb06ebf8e54fb361540000d0173a3dae509137ae9385e3e32f1c7520e6665a379c91c9fb4c0905bce3cad417bac9522e79ad3710960ec2666a82f98ca6ece56f51461d9f0bbf2be5558c3b71f40268ca1e32be2dbe52248e62d61fe2fb0082cae509517d1a938b184c4ad5b98391a805b8c8302e8caa6011564f490623aae3208cf8e1d44ede9fc28b4c2be6853e1372d00000cea43576aeb152622e8ab5dadb165883f4e48e57fb9b9549b66c028622cba4b01316cadf32a8ab6f4fdbaebd267ebaff989ee0e4f6525e9ccb8bf0cbebc55f138ae403fcce8134142c2a93718e6f75ee431624906ce834583a9b78ca3b4c2025a1ab96b01462c8ab2d36aab550e8eee7a5fe32dbd090e8e2474b979e534a604bf5e55ab368500000d080368a2e74517e8ea645e2233be0791ae4a15c6c1cfa89d82c19b5d2dbb0181e94c8bd2f6eaba8d0e28ed3464b72e964a342e6a650219d1a0b938be835a1d37804024acafd3041aea4d2c7ee5f25f913069088e8e7f8537b9af1ca746c5a45b5737b00090ac9152e3d299b519a8f0c26505ae9248b30e4f1508d1e8d4bc96bf5d5481b6b200334cf40354eaf9a91b8ae84e5d56321707b26e43559c49bfc49416c0145e64ba7341920cbc2307cab64d0312ea156a7430e489638e2ec54d39c200c87ebe2f56e737d3808cccc8335b3acde53012e6c65ed1b0cbc8ce4e92854a49b1eca198c30958303a39c0b90c6862bef2b8f11324ef8e5fdeade6c96e6e3e64cfe9da80abf2c0205567b5fec0000d08c38e02f5d51632e9275e5132a80792ee7b85b049c4c0a360c1035cefbbfd81c88c9712f57ac80106feee0867882f4cca928e4c252281da10c25abe2558363710005e0ca42317d2d18d20f6e5fd6083af6507f4ee661535d1a4c0ad0ac3d35d8c386bc073cc7272f5a2a18116c2f31e60e02e3c8913ce37d4d931f3e4b034beb553a2b71c80000cd633740afc0520cee8215dab3185080fee23b56ae9b9a898c4c09560bd3b41c0f9acb00318cac419013aeb0268baaf8789c1ae44353421c860c58ebe8756a5b82a0085ccd2332cf2c3193aaee7bc5ef331b90925ce7aa56ea9b7dca74ec2aa5989b8bb8117cca362cc0aa5210c4af0575fa1adba0950ee3f94c549e54ca8e8bf2056bbb67100000d0f8385aadd351a6aea545e253342c7d6ce6085d3c9cb3c9b08c1605f28bbf882326c77e3038aca190bf0ec676338ae950a090e8084ed79cd44b4e8befe598eb7d500030cb2530c1ade8d2710e5c45ff5301c48594e76b55671ab20ab42c4ce5ac5b80800afec8132d9aa9ccd1b9ef29a6385ae92c87f2e4354f341e9e4b7e4bf20544db69fc00c2cdcc340330ae11df0e9185d4bb25ec7f9ae5a5586f9c00c9472bfd5600fb9c3415b0cbe831822b0750654ea3b6b45b04149a30e22d55a91ca58cf34bdee57fc382600e26ccad3466ad10d2a94e6a75edd3056889a4ea4f567d1aee49edec2cb5835398980d64c8242c112b01d1108eec561ea2de689acce34e4df61d618aef2bf4354f9363040000cf143abcae9f51428e9d45e5f32aec75ece72359ac1c4fca0d2c0cb5c5d3cf481912c8642edd2d83d0a26ed4266042f4a8a60ae63950c91d5a4bd8cbeb7594eb6ffc0380cb0d324e2d7152416e6c3615e2ffec8412e5c851fa9aa58b308c3935c2838d500516c7542ec22a31d14bcf5a662daae4188e24e2b64f579f78cb33cbeea53dfb70d00000cdad35ed2f00d2810e8055d90b11448536e3c158849b6f49a38bfa462c73a91811aec9ef331aabb84fea8eab667542faa49fd4e5c551df9d0e8c0aebf245618b8f40055acd8833a22be153512e6e45f09311088f48e8e758c41b3b0a4c4c279598d392501300c9802cf62a6e50f46ef955fbd2daf8920ae32c4bc11e0d4a4babfe5562eb6a300000cf7a

private def signed6 : Array ℤ := #[
  4881, 6463, 4713, 6638, -6751, 4053, -4901, 6871, -1860, 1394, 7071, -3644, 875, -5336, 7062, 7085,
  1724, 4696, -2722, 2158, -3993, -7085, 6778, 283, 5961, -7085, 3398, -3572, 5997, 1723, 423, 4634]

private def packed6 : ℕ := 0x52d8395d55e58fc5470fe3fa248f9ef03f6fa09d64ca3cef55e7405412f48b5efcb830c12f6e5424d0e376f1e2fb79062f0d435889ab1552ba0c0425e49bf154048ae02f4c96b9e957294fbe473193d59c9ef0f30b69bd1b330af40fd2c71c8bfb987396fa962eb7ad335525312b66f6d2fa80e9990d4f58772bfd92d4ec18158f0be88403cee3b7511c3c2d96338fbd87000be44c921eeffd6e171be8c996ef548751c4014083c3002831672e9ad34710fcc744eb136cf6670b545ad529fb53ed2c0ab5b433f7c00eb2e1b8515f381e97a08fbbc7202bdc40a276f2d66a5f1b960a8caf6007031bfdc075dafce02c852ebf5484d0f226bf92f81cf9a30daf563a2bc051fd0c3e9599c3eac40000e50154863abe95a6cfc8f71dd3ea348cb6f3476f639c530a8cef5547361c279086c4fb772fe7b05bd39370ea571d6b01ed0f470b645a222be7d3304c01f5c10bec48081ee1e64df5b835566ecfdd6744e3d6cc96a4f17769309aa10b42cf73572d4bf96c7354fc463027ad99d4f5d15106c89afd5cf18d0c2556e3acd4923e0c13e5813be7440000e3d352bfbb3656842fc427050be7c497ecf0b66baa1bf109d5ef6117740c0e207a80fdab32d92f3d930430ed1739e30698fecd0b005aeaaa4fd3880c04b5ac34018c0ba4e25d4e8137af984b4facc72d63e250a89ef1536b791bfd8adf0f6eb70a63fce47a3f00822d9d2ded13cb1103a6bf2af020f42f0cdc5582ac9651ef6c2065a1cbe8e00000e56953b538a395ff6fb8b7104bf2ec9100f1a071919cbf0a03af78674804198c8d76fbe93166af9cd3e170f836e09304e901ab0eab58022a9e52876c0c45cedbf07c03bce0534dea392ed6d1cfce97412bd55c9c48f1136a1f9afe8b18cfa6b71783f5c47730f9c52e1a2daad5961125b6deb303f8e6b70bf757eeacf4128a6c1fe58953eb6c02e2e4404fd3bc9d964dafb517021bec0c9384f1686cc01c7609d8ef5a175f1c0180802aff9e321c2e531350f0ddc762c30ea8f9390a325c9faa1614214c18f5b4bbf6ec1110e1de5014b87917480fccc720b3d8649f44f4046ac19b580a500f9ce704fbfd3c7978fe792d482e7754345106c6be7af378fc850dcc5697ab1612480c310593cbe6b40012e58b55673a0195858fc03714cbf1b88b8cf13e6e089cdb4a58ef559731542e208340fb062f3230c7539fd0e9f706c30b810a9f0cd358d12b3cd2e42c0b95c15bed680654df334f7ab8da9682efc5376653d6389810ef6768f79ad50b712fb0e7289bf6a071acfde82f8e2e1d14a4516a16ce92f8b4ed9b0b3057332dd0528b2c311587abea2401aae418516eba78169c2fd62706c3e2e0995aeff86c0c9bac8a256f5eb7818c03387f34fd3833abaee992e5d0cf4724b3104101bd0c875a082a80d33acc07c5a66c03c008bee2be5035b78d57f0efb8b72483ddf8a598f2926bec9bb90a9f0f61070dabf6487f58fe272e75ae7b93dfb103a6c0aaf33cf05b0be05502abe851bcac3ec59bfbe44c0000e5f4525fb9ab95dbafc1b711dbfe688e32f0a1702f9da88a502f583742140e888a1afd9a308f2f24940970d796e7b3003104ad0e0a58372ad152d34c0a05dbb3ed18051edf3a4cc83a381709cfb44737abd72c9dbcf25669c11b334ae38fe4871b23f970744efb7a2efaad6395425119c6ec9aff40eabf0c7a58242c4492ee6c1115930be6a8056ee4b45191bbdc562a4fc887014be8b49118f10f6d8a9c1c09a7ef5d77531c05a48516ff2431372ee3532e30f1a74d3b187cf5550a7d5b5829fc93d1ec0b85aee3f37c0d2ee0c051d5380e17808fb17721f3d7a4a14cf3866a651b838aa0ef7177026c021476a0fc022cda2f081468b0ed46c242f554f8570eb4560b2b7ad20cac4fc59d13e9300000e6005409bb0e55b10fd43715fbee508d96f2906ed59c758aa16f5bb735842324880efbfb304e30105379f0ea7714c306c10db30c3459a2aba2134aac0895bb8bf07c09b2e0fc4e39b82356664fd4874ebbd8149550f0bf692e9a8d8b338f84d734b3f71872a4fb6530762dd514d9313f86cb82f8a4f2c70b4856c0ad1d524d2c2375818beb7c0016e2d75338bb8716832fb957069be2a0969cf1cf6bb39bba49e7af68d76a94128c7b80fc9f32702f87d31b50e1b731a30b78fd730bd45a692a5353a2ec0695b00bfd380d2ee1604ef0b7bf582a4fa1d72573de50a788f2086b849bc7caf46f65b7095bfa7c7baeffb22df22e3313bb711336bc92f0d8f5730bfc55f5ac4f11da2c3105aa2be7200000e66c543038f096088fc427120bf720925ef0e071001d01ca15ef6707514c1df88eacfb0231d22fe7d3d590ecc6e3b3001d003d0f6c57ff2aa312958c11b5c67bf4c40440df624d7e397c16b40fc5073763d6d49b08f1c96a239aed0b2f0fb8671653f8087666f8dd2e5aad665578513746da3aff24e7e10cd157bf2cac12a34c0f158a63e998036ce34050463cefd6564fa9b700a3e7e894d8f0a36ccf1c34c9c7af62876883fef8818cfe973289ae9a5365b0e9275a5313a8fa8d0b0e5c1a2a13943d4c0895bd4bfb3c1288e0ea508838401728afc2e722abd9f09e0cf4ad6ad81b578a624f8b5705ebfaac78a2fda02cef2ebed418d0fae6bb8af31cfddd0ce556bf2aee92304c41f5945be8640000e48855e63a5055906fb4d716dbed888c58f1fb6de59c994a6acf5e672fe432948498fc122f69b11413b270de16fc83069d09170d9d58cfab02d2fdcc11b5ca0bed1006f0e0224f0ab88d96842fce975c53d4d09958f02668f89ae70b896f9f472713f910710afd0c2fc3add71488717b76cb72f65ceec70c125758ad869272cc20658793e82400dee32151e53ac796b80fcbc704f3ddcc9a9cf1126c711b980a12ef56778b3407887dccfe41341daf3292fd90dad71b3b0b4d03330d5659892aba9354ec0e45a73c081c0a54e1c54fc3b79b57d08fae2726d3dcf0a474f3456c761baa0ab10f68b70babf8c87df6fefc2e3c2e3493eb310716be4af264f17d0cc55572aba251abcc2de5a15be62c0000e4ee

private def signed7 : Array ℤ := #[
  4974, 6164, 6458, -6956, -4992, 6872, 1821, 7144, 1031, -5610, 7144, 2877, -2780, 2655, -7144, 6871,
  5647, -7026, -3627, 6110, 953, 5057, -6540, -4823, 6383, -4357, -6723, 1345, -6950, 2662, 5221, -7062,
  -2474, -4912, -2209, 4383, -6686, -865, 7144, -3680, -5600, -706, -4800, 4117, 4046, 6708, 3878, -5202,
  -948, 1958, -4030, 194, 6761, 7144, 5114, -2265, -4025, -7144, 162, 6239, 3054, -4001, 1616, 1424]

private def packed7 : ℕ := 0x6ab541a85a1ed343b7795cad3c8d6d241f7fe0aae00a16301aa861ac646ce933280b4c5e3d1954f472c1a7999bd6954ec524d673c92cf61837cc07a7a18ca5c06d9b13d550c8bfe05a6b2fee1891a414a50bf4f54476c91b68d1cff2a567a5dc96fc835b0f6f2e802d04daedf2c1a869aaf909157530fc5a08b7ed14504f7b0598ec0b6c09a2f36b682e44979a5852e7c7623c8f0c910923bc7d8aa9858981300848728456e0e17729374d11bbf0d3f532d357c693fb7d3f93246977922bcfd9396c10775a0cab8077e9142e5664bdd49ae26ff198730c1add1028f50f78159ba251689235d7946ca0a8869511bc2c042ef1da8532a6882f32f71121f5340d56403745934fefa5f5a1c40af0012af3bb6d47c2aad9ef52fe478c5497048a9125c47f3229c78a7bd012d8577c7924e49925a14bab3df8d42272e827a77bdb7557dd22e975e92da318a18c0a47639ca9347103185451dd3e7019fdd00ee8a9ec077d03aef3b075e51aad9255b25037ba24931882a1111f2ff72d561abe930818387afbe519ef2ff8572cb8d1d37a6f7b65870415b80386f45e6ab2c3a05af912e9a7673c8894957725127b08a93bc9b5eff44896745c94d9e126834f2f3ccbd3c9f2baf7b73be12d4563236c76d22c74d8d44c13c74b44b40474c5127b52b2bdfe1b8d3001688aa42939152ef3ad79ab9c4691cd322bc79bec96848b01155e2d152d9d59e812a9c82ee2ebe11e193128554a380a933baf8265bc1c090c0000f3956b9241725a49731d97701ca2788ed5241d81d1aa3a49e3b039a86a5c6b04eba527444d2a3d83d4a592c6079e8bdd554a41263e72c42caf180f8c09d78bcca8d86ccd15ab51f1bf25da438ffe68a26c0e1d08acf46676f49b2751fe727957a4dc912886e70f012dabad5b1b5ed2d0b8518b071512ff2e9158ad387d1405cf783592d40a4c06a0f270676045079a8d92e367644c967492c3246b7c32a9e909b50ffa8878c45658ddfd27644ddfbb9f142732b457dffbef954171249779702bea996d8c2a1764dcae947a47160c551a3eb05a8a6ffeb8740412c50c56f63d781d1b61113e9249e7957499488a2d13552ce4ae4b9a34b2bc582e1af26d245f321d56e6b6fdd3a74f94f5998406e002d4f3b76e28c1ee99ce12fec77d3c9e6c896723e97dd72a4e4a3b300518570c7fb4e115266b4aabbe64545472db97a4fbebb1533524667487ad5b586c2c04b77044a8146f3515a15387bf40da118ff6b8cb8408e505e6f54775ac1ad81285f26417b1ec8f9c818b12c12f062df7da6d3321983812f73d16b92f0557a839cd93d74f77f592d40b680646f6476961c2e21b3032fb7768f4862c979923d87b34291ac9ff0fef98a3f45b54dc01274e5001bc20939cb2b6c7b4e3f1dd472924f3756d2c7a58952c0cc7457cba9c71cf143b545c3db3db32cff3f87e9c1d9911c4f4cb7a749c0211915229b7a594954c8f3513032e352e60da00f2a9d83062ee491aed30e754bdb79e9305ef83e5a99c0b400000f4206a3cc1f69a14f331f7703cb1808c0b2359806fab23ca28902bf8636c6230e7ef28ed4bf63ccf94d912d3679cfbd8714d43259d734d2cb218452c0d8798a4a7e46e2f12e05115402f1a5bcff6688f240f9d0ac0f48f764c1b4e91bab2b727acdc94d4841310532ee3ad13db0b12c4385f72fdc916a53027598bb8341469cf74059fcc0eb40b42f46868a3c4465a4f12e5c7637c8d34901b23117cfe2984c9916ff9a874745440e27528334cb9bc3953e4d2c837ca74008d3e8123e378152bd1191e2c1a97575cadb87665133656dabe1e9ac2700328754415c90efaf5bf77929b869179f23a4793bca510875f10de2c462f3a9a69129a4831e2f26520e7351955e8b712535f8fb725a9ec095c018af4ba6ccb42fa99f992f17782d495148bfd250d7ea429c58a905001a855d474b8e5e3268a4c11bdad5408f2f9d7ab33dff9564923b97569ad5d58bbec10e76434a72071b1176a5246bebbd9f5500608b3c40869025ef47b76051a9a123e524fb7c34490c481eb103e305f2d7c1aa1f2f6983b22f72d1b292f1b56b9b91a93920f73b58a4c19f003f4f3626b2bc3f11adaf2e5b768cc89449427262b7b12293849c9affc088cfc6100dab9276f4ec0bd1613e292af97bb1be60d446324407650ac4cd8ef2c1217539cb320757f137853213db39b6c30130884d4249d13ecf44179249c0711e29223c79c84941c8c71148e2d5e2de359dbd2b4d82c4aebe51f5d304855bc37c353262f7a65c47c07580000f4986c0d41839a66d30bd7706ca6ac9033235d81402a7d09f6d0284873a46f70ecc3265d4d95bdced48af2c697a1abd88948d926ff72762c6e581dac0f47830ca6bc6d5114ba5185bf731a42aff4d898a40c21076cf40277789b15d214b28b07a3c4936c856910102de5ad22db4112e2484773024114152f6b5832b835141eaf7fa597240b5c084cf1706787c559daab52f52762d4925093c123a67bf529b5c9a14ff5b8822453d0df4b28574e4d3bca5440f2bfb7d78bf49542b523df78eaac14d9898c19b76d6cb2107bbf1518558dbe645a8a2ff58875fc10650b22f6e678a31b609150d2385796649bb088b7127c2ca6ae931a2952b0782e0aee8d25b73282575db6f0938f8f8c45a11c08900250f2b46ea7c23c99d8f31087796c9a3c8a3324a67d4baa0c4a4ed00468559c8428e26d257f4ae33eb1146eb2ed57a87be6cd51ad2530740aad1698792c0ad778f4a61c6fd116905317bef3da12d00018c1840c4106f2f42b75ad1aea129e325277b9cc8f2c80e911e52f3badb1da62b332f84212f29517e52fe558213983d3beef80158b240f9404bcf55069d843319b4f12f1176fb487d898db23777b26a91949ec8ff448ad9c58a4db1926b55073bc6253ab92a697b88bece9482725c274ee2cbb98a18c13474524bef87279134253ea3d8e9b1270058880ec187d10a0f57e7afe1bc391a25232f79d3494cc8dd313d82dd42e19da0c729d582e02f0791c1d3111552db77312f22f8385b03c07680000f31a

def amplitude (k r : ℕ) : ℤ :=
  match k with
  | 5 => signed5[r%16]!
  | 6 => signed6[r%32]!
  | 7 => signed7[r%64]!
  | _ => 0

private def value (k r : ℕ) : ℤ :=
  let m := 2^(k-1)
  if r<m then center k + amplitude k r else center k - amplitude k (r-m)

def price (k h : ℕ) : ℤ := value k (h%2^k)

private def packed (k : ℕ) : ℕ :=
  match k with
  | 5 => packed5
  | 6 => packed6
  | 7 => packed7
  | _ => 0

def potential (k h : ℕ) : ℤ := (((packed k >>> (17*(h%1024)))%131072 : ℕ):ℤ)

theorem price_mod (k : ℕ) (_hk : k=5 ∨ k=6 ∨ k=7) (h : ℕ) :
    price k (h%2^k)=price k h := by simp [price]

theorem price_split (k r : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (hr : r<2^(k-1)) :
    price k r=center k+amplitude k r ∧
      price k (r+2^(k-1))=center k-amplitude k r := by
  have size : 2^k=2^(k-1)+2^(k-1) := by rcases hk with h|h|h <;> subst k <;> decide
  unfold price value
  rw [Nat.mod_eq_of_lt (by omega : r<2^k),Nat.mod_eq_of_lt (by omega : r+2^(k-1)<2^k)]
  simp [hr,show ¬r+2^(k-1)<2^(k-1) by omega]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def valid (k r : ℕ) : Bool := decide
  (MahlerSeedScores.upper (r%2048)+potential k r ≤ price k r+potential k (3*r/2) ∧
   potential k r≤(maxPotential k:ℤ) ∧ |amplitude k (r%2^(k-1))|≤(osc k:ℤ))

private def good (r : ℕ) := valid 5 r && valid 6 r && valid 7 r

set_option Elab.async true
private theorem part0 : ∀ j : Fin 64, good (0+j)=true := by decide +kernel
private theorem part1 : ∀ j : Fin 64, good (64+j)=true := by decide +kernel
private theorem part2 : ∀ j : Fin 64, good (128+j)=true := by decide +kernel
private theorem part3 : ∀ j : Fin 64, good (192+j)=true := by decide +kernel
private theorem part4 : ∀ j : Fin 64, good (256+j)=true := by decide +kernel
private theorem part5 : ∀ j : Fin 64, good (320+j)=true := by decide +kernel
private theorem part6 : ∀ j : Fin 64, good (384+j)=true := by decide +kernel
private theorem part7 : ∀ j : Fin 64, good (448+j)=true := by decide +kernel
private theorem part8 : ∀ j : Fin 64, good (512+j)=true := by decide +kernel
private theorem part9 : ∀ j : Fin 64, good (576+j)=true := by decide +kernel
private theorem part10 : ∀ j : Fin 64, good (640+j)=true := by decide +kernel
private theorem part11 : ∀ j : Fin 64, good (704+j)=true := by decide +kernel
private theorem part12 : ∀ j : Fin 64, good (768+j)=true := by decide +kernel
private theorem part13 : ∀ j : Fin 64, good (832+j)=true := by decide +kernel
private theorem part14 : ∀ j : Fin 64, good (896+j)=true := by decide +kernel
private theorem part15 : ∀ j : Fin 64, good (960+j)=true := by decide +kernel
private theorem part16 : ∀ j : Fin 64, good (1024+j)=true := by decide +kernel
private theorem part17 : ∀ j : Fin 64, good (1088+j)=true := by decide +kernel
private theorem part18 : ∀ j : Fin 64, good (1152+j)=true := by decide +kernel
private theorem part19 : ∀ j : Fin 64, good (1216+j)=true := by decide +kernel
private theorem part20 : ∀ j : Fin 64, good (1280+j)=true := by decide +kernel
private theorem part21 : ∀ j : Fin 64, good (1344+j)=true := by decide +kernel
private theorem part22 : ∀ j : Fin 64, good (1408+j)=true := by decide +kernel
private theorem part23 : ∀ j : Fin 64, good (1472+j)=true := by decide +kernel
private theorem part24 : ∀ j : Fin 64, good (1536+j)=true := by decide +kernel
private theorem part25 : ∀ j : Fin 64, good (1600+j)=true := by decide +kernel
private theorem part26 : ∀ j : Fin 64, good (1664+j)=true := by decide +kernel
private theorem part27 : ∀ j : Fin 64, good (1728+j)=true := by decide +kernel
private theorem part28 : ∀ j : Fin 64, good (1792+j)=true := by decide +kernel
private theorem part29 : ∀ j : Fin 64, good (1856+j)=true := by decide +kernel
private theorem part30 : ∀ j : Fin 64, good (1920+j)=true := by decide +kernel
private theorem part31 : ∀ j : Fin 64, good (1984+j)=true := by decide +kernel
private theorem exact_table (r : ℕ) (hr : r<2048) : good r=true := by
  let j : Fin 64 := ⟨r%64,by omega⟩
  have hi : r/64<32 := by omega
  have eq : r=64*(r/64)+j.val := by dsimp [j]; omega
  conv => lhs; rw [eq]
  interval_cases i : r/64 <;> simp only [Nat.reduceMul,Nat.zero_add]
  · simpa only [Nat.zero_add] using part0 j
  · simpa only [Nat.zero_add] using part1 j
  · simpa only [Nat.zero_add] using part2 j
  · simpa only [Nat.zero_add] using part3 j
  · simpa only [Nat.zero_add] using part4 j
  · simpa only [Nat.zero_add] using part5 j
  · simpa only [Nat.zero_add] using part6 j
  · simpa only [Nat.zero_add] using part7 j
  · simpa only [Nat.zero_add] using part8 j
  · simpa only [Nat.zero_add] using part9 j
  · simpa only [Nat.zero_add] using part10 j
  · simpa only [Nat.zero_add] using part11 j
  · simpa only [Nat.zero_add] using part12 j
  · simpa only [Nat.zero_add] using part13 j
  · simpa only [Nat.zero_add] using part14 j
  · simpa only [Nat.zero_add] using part15 j
  · simpa only [Nat.zero_add] using part16 j
  · simpa only [Nat.zero_add] using part17 j
  · simpa only [Nat.zero_add] using part18 j
  · simpa only [Nat.zero_add] using part19 j
  · simpa only [Nat.zero_add] using part20 j
  · simpa only [Nat.zero_add] using part21 j
  · simpa only [Nat.zero_add] using part22 j
  · simpa only [Nat.zero_add] using part23 j
  · simpa only [Nat.zero_add] using part24 j
  · simpa only [Nat.zero_add] using part25 j
  · simpa only [Nat.zero_add] using part26 j
  · simpa only [Nat.zero_add] using part27 j
  · simpa only [Nat.zero_add] using part28 j
  · simpa only [Nat.zero_add] using part29 j
  · simpa only [Nat.zero_add] using part30 j
  · simpa only [Nat.zero_add] using part31 j

private theorem at_residue (k r : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (hr : r<2048) :
    MahlerSeedScores.upper (r%2048)+potential k r≤price k r+potential k (3*r/2) ∧
    potential k r≤(maxPotential k:ℤ) ∧ |amplitude k (r%2^(k-1))|≤(osc k:ℤ) := by
  have check := exact_table r hr
  simp only [good,Bool.and_eq_true] at check
  rcases hk with h|h|h <;> subst k
  · exact of_decide_eq_true check.1.1
  · exact of_decide_eq_true check.1.2
  · exact of_decide_eq_true check.2

theorem potential_seed (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) :
    potential k 8=seedPotential k := by rcases hk with h|h|h <;> subst k <;> decide

theorem potential_le (k h : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) :
    potential k h≤(maxPotential k:ℤ) := by
  have a := (at_residue k (h%2048) hk (by omega)).2.1
  simpa only [potential,Nat.mod_mod_of_dvd _ (by decide : 1024∣2048)] using a

theorem amplitude_bound (k r : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (hr : r<2^(k-1)) :
    |amplitude k r|≤(osc k:ℤ) := by
  have sm : 2^(k-1)≤2048 := by rcases hk with h|h|h <;> subst k <;> decide
  simpa only [Nat.mod_eq_of_lt hr] using (at_residue k r hk (by omega)).2.2

theorem edge (k : ℕ) (hk : k=5 ∨ k=6 ∨ k=7) (h : ℕ) :
    MahlerSeedScores.upper (h%2048)+potential k h≤price k h+potential k (3*h/2) := by
  have a := (at_residue k (h%2048) hk (by omega)).1
  have d : 2^k∣2048 := by rcases hk with h|h|h <;> subst k <;> decide
  have raw : 3*h/2=3*(h%2048)/2+1024*(3*(h/2048)) := by omega
  have term : 3*(h%2048)/2%1024=3*h/2%1024 := by rw [raw,Nat.add_mul_mod_self_left]
  simpa only [price,potential,Nat.mod_mod,Nat.mod_mod_of_dvd _ d,
    Nat.mod_mod_of_dvd _ (by decide : 1024∣2048),term] using a

#print axioms edge
#print axioms potential_le
#print axioms amplitude_bound
#print axioms price_split

end Antihydra.MahlerMarginalTables
