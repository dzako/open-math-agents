import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1
/-! The 208-vertex map with face sizes 3, 5, 7 and 39 is the example of Luca Ghidelli, arXiv:1708.08502. The dart tables below give its rotation system. -/
namespace PccRacer
inductive B where
  | l (n : ℕ)
  | b (l r : B)

def chunk : B → ℕ → ℕ
  | .l n, _ => n
  | .b l r, k => if k%2 = 0 then chunk l (k/2) else chunk r (k/2)

def word (t : B) (i : ℕ) := (chunk t (i/128) >>> (16*(i%128))) % 65536

def allAt (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => if f i then allAt f n (i+1) else false

def Seg (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

theorem cert {f : ℕ → Bool} {n lo : ℕ} (h : allAt f n lo = true) : Seg f lo (lo+n) := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [allAt] at h
    split at h
    next yes =>
      intro i h1 h2
      by_cases e : i=lo
      · simpa [e] using yes
      · exact ih h i (by omega) (by omega)
    next no => contradiction

theorem join {f : ℕ → Bool} {lo mid hi : ℕ} (L : Seg f lo mid) (R : Seg f mid hi) :
    Seg f lo hi := by
  intro i l h
  by_cases m : i < mid
  · exact L i l m
  · exact R i (by omega) h
end PccRacer
namespace PccRacer
def srcTab : B := (.b (.b (.b (.b (.l 0x101010100f0f0f0f0e0e0e0e0d0d0d0d0c0c0c0c0b0b0b0b0a0a0a0a090909090808080707070606060605050505040404030303020202020101010100000000) (.l 0x9999999898989897979796969696959595959494949493939392929291919191909090908f8f8f8f8e8e8e8e8d8d8d8d8c8c8c8c8b8b8b8b8a8a8a8a89898988)) (.b (.l 0x55555454545453535352525251515151505050504f4f4f4f4e4e4e4e4d4d4d4d4c4c4c4c4b4b4b4b4a4a4a4a4949494848484747474746464646454545444444) (.l 0xcfcfcfcfcececececdcdcdcd))) (.b (.b (.l 0x3332323231313131303030302f2f2f2f2e2e2e2e2d2d2d2d2c2c2c2c2b2b2b2b2a2a2a2929292928282827272727262626252525242424242323232322222222) (.l 0xbbbbbbbbbabababab9b9b9b8b8b8b8b7b7b7b7b6b6b6b6b5b5b5b4b4b4b4b3b3b3b2b2b2b1b1b1b1b0b0b0b0afafafafaeaeaeaeadadadadacacacacabababab)) (.l 0x777776767676757575757474747473737372727271717171707070706f6f6f6f6e6e6e6e6d6d6d6d6c6c6c6c6b6b6b6b6a6a6a6a696969686868676767676666))) (.b (.b (.b (.l 0x212121212020201f1f1f1e1e1e1e1d1d1d1d1c1c1c1c1b1b1b1b1a1a1a1919191818181817171717161616161515151514141414131313131212121211111111) (.l 0xaaaaaaaaa9a9a9a8a8a8a7a7a7a7a6a6a6a6a5a5a5a5a4a4a4a3a3a3a3a2a2a2a1a1a1a1a0a0a0a09f9f9f9f9e9e9e9e9d9d9d9d9c9c9c9c9b9b9b9b9a9a9a9a)) (.l 0x6666656565656464646363636262626261616161606060605f5f5f5f5e5e5e5e5d5d5d5d5c5c5c5c5b5b5b5b5a5a5a5a59595958585857575757565656565555)) (.b (.b (.l 0x434343434242424241414141404040403f3f3f3f3e3e3e3e3d3d3d3d3c3c3c3c3b3b3b3b3a3a3a39393938383838373737373636363635353535343434333333) (.l 0xcccccccbcbcbcacacacac9c9c9c9c8c8c8c8c7c7c7c6c6c6c5c5c5c5c4c4c4c4c3c3c3c3c2c2c2c2c1c1c1c1c0c0c0c0bfbfbfbfbebebebebdbdbdbdbcbcbcbc)) (.l 0x88888787878786868686858585858484848383838282828281818181808080807f7f7f7f7e7e7e7e7d7d7d7d7c7c7c7c7b7b7b7b7a7a7a7a7979797878787777))))
def srcN (i : ℕ) := (chunk srcTab (i/64) >>> (8*(i%64))) % 256
def dstTab : B := (.b (.b (.b (.b (.l 0x8111b1a0719180e070f18170617160c0b060d1505060c0a09050b1413050a12041110030f0e020d0c0b010b0a09080001000702000306010400020504030201) (.l 0x8e9aa4a38d8c97988ca2958b8da1a08b96a19f938aa089949f889e9d869d908585919c9b849b9a8e848f9a9996838c98988d83978a8296959481828b7f809387)) (.b (.l 0x5661534a605f49545f5d485e46475d5046515c5b455b5a4e454f5a594c44585756444d574a43565542434b544041533f3e523c3d51463b4751503a4f4e394d4c) (.l 0xcbcccdcecbcfcdcacfccc8ce))) (.b (.b (.l 0x3f33283e3c27293d2f263c3b26303b3a2d253938252e38372b24373623242c35212234271d33311c1e321b1d29311a302f192e2d23182c2b17242b1615162a21) (.l 0xb0bcc4afafc3b9aeaebab5c0adb7c2c2b8adacc1acabb5b6abb9bfb3aac0a9b4bfa8bebda6bdb0a5a5b1bcbbbbbaaea4a4afbab9b8aaa3b7b6b7a2abb6aca2b5)) (.l 0x6c78756b6d81806b7681736a807f69747f687e7d65667d7065717c7b647b7a6e646f7a7976636c776d6378776a62767561626b745f6073675e725c5d5e685b5c))) (.b (.b (.b (.l 0x2015222a1f152114201e1c141f282713122912141e281a101127101b260f25180e0f19240d0e23160d1723220c2221201c0a1f1e1109121d1d13091c1008131b) (.l 0xb4a1a3ad9fa0b39eb2a79d9ea89c9b9cb1a5a6b1b09a99afaeadaaa198ac97abaa9596a3a99f94959394a0a99d92a8a7929ea79190a7a69b909ca68f8fa5998e)) (.l 0x71655a667170596f6e6d586c6a61576b5556626a5f545569535460695d52686751525e675b5067664f505c664e4f65594e5a64574d634c4d58624b4c6155604b)) (.b (.b (.l 0x42384b4a3637434a35364940343541493d333e483f3332483c313f4730313d473a2f30462f3b45382e442d2e39432c2d42362c3742412b4140342a354029323e) (.l 0xcfc7cdc6cfcecec9c3c4cac8c1c3cdc2c1c9ccbfc0becbc5bdbec6bcbccac3bbc4cac9bac8b8b7c1c9c8c2b6c7bfb4b8b3b4c0c7b2c6c5bdb2bec5b1b0c5c4bb)) (.l 0x7e927d7e887c7b7c91858691907a798f8e8d788c8a81778b7576828a7f747589737480897d72888771727e877087867b707c866f6e6f85796e7a84776c83826d))))
def dstN (i : ℕ) := (chunk dstTab (i/64) >>> (8*(i%64))) % 256
def revTab : B := (.b (.b (.b (.b (.l 0x74431a06506c62178360683817c5a0605b15c2d0a4170c053050160bc25084130a04e1281209c45044420fc0d0ec37024330b82a0102b0982207c0301c020700a0040c0640503c00020150400e02c06) (.l 0x852419a6638420f8e239832618be0984e5d962088d65e95a2881e598062c95dfe94a4f7de4c879f47ce2192e477c24490e167be189023f8cdee83a3b8ea117b237811e88d2308ade47ae0b771e08a5fb)) (.b (.l 0x5096f4e1145a9664453d59d5e4396241d0b57d2e4193056956411575492640d2854d4f4750152d485110048d49454fd515403e0fc46d3c3c0f54e4ec3a135380e44c9083710a4cd2f3652b49cd64891e) (.l 0xbeeffc0f06beb08c02f9c26fdbc705))) (.b (.b (.l 0x3b8c1258e938892264e62c89038cdd23cb7378db2a88d35cd4230af354d028489344cd2148829cc91f081314931b8c22e46a1c8bd19871270ba18cb62cc612b8ab2185c298a21648b28c55148542787d) (.l 0xa52c0b8293a4adcada8da32b9a9ad0a2eafb6ad9aca88a1ad4a1e83aa2a9a02b5b3aa09fed19e6a4b3e77b2ec79bec4a5a6c9ae99b0ebfaf2bba3a6899e91ae2b7ace7c99aaeaaead98a82aaa84982a7)) (.l 0x651c46dd9166de6785906f5e76c18c789de625b577d86769d65ed7f75da65e9a874dcf5e1cc7299e5dda072dc76ed7665dc06657470dbf635706f1b85b17364db4591686c582585ae5655c5818855158))) (.b (.b (.b (.l 0x1e4512009f1dc501fc4d1ec731ac4c1d8972504811c9b1104f1d4981903d100950f0692443a2385d0d4391808a0c83421c560c458210820b0831f87a1b0241e07410423118701bc490806d0f81e12c67) (.l 0xa8e5f9968a9525ba8651a7a73936509da4a91649a6e6d9ba98a5e428f690a3e899f65c8f2858da819fa2e8ca649ea558aa3189e2d96a7b93a259e274892539d622876729c246872489c61a8666a8fa15)) (.l 0x6a97c5457e6ada7535a367d9a529966396d519924f9435c98f5953b5058a4dd3a5ad8b5753461d834c53658d845552d615804a92c56d81495295f54e491505e5474857547120531714651f5b93f5a518)) (.b (.b (.l 0x3e4d24691632ccf3fd17320ca448f130cc73d113394bf3ad103b4c02f10f384b83bd0c2d4bb39d0d368b12d1092c0df414d32b5022a4ac360fe294a83e8cc290ce3ecf6280f73c8c4274c63cc9a2f8ea) (.l 0xc2aedc0ae9c2f07c12f5b7ae2be2eeb5eddc06dbb5af4bfaccb4ecabf2e5b16c9ba2c2b06f6b7ebdb86f7bcababc2b1ac2d5bceefb62acbaecda8ab4a7ea5b4aeca76eab9ac6a72c8b9e9aa56e4b8ebe)) (.l 0x76626751d8801d2735d188df57da2087dc97161b85e1270a0d815e57060a6d9ba7aa06775b36e6026bdb278e03755ad7fdfc6a5ac76dfd695fa7e1ce691d07e5a2675a17c9c6671c87c5be655ed7a598))))
def revN (i : ℕ) := (chunk revTab (i/64) >>> (10*(i%64))) % 1024
def rotTab : B := (.b (.b (.b (.b (.l 0xf03f0f83d0e03b0e8390d0370d8350c0330c8310b02f0b82d0a02b0a829090270982508023088210741f0781a0701b0581906017048150501303c110400c0380d0200b0280901007018050000300801) (.l 0x8f63f8fa398f23b8ea368e2378ca358d2338ba318c22f8aa2d8b22b89e298a22489a258822388a218721f87a1d8621b86a198521785a158421384a118320f83a0d8220b82a098120781a0580603809fe)) (.b (.l 0x5013f4e93d4f13b4dd394e1344d9354c1334c9314b12f4b92d4a12b4a929491274992548123489214711f4791d4611b469194511745915445134490e4410f4290d4310b419094210740d054110040901) (.l 0xc230bc2b09c1307c1b05c0303c0b01))) (.b (.b (.l 0x300bc2f8bd2e0bb2e8b92d0b72d8b52c0b32c8b12b0af2b8ad2a0ab2a8a9290a7298a5280a3288a12749f278992709b2689626097248952509323c912408c2388d2208b2288921087218852008320881) (.l 0xaf2bfafabdae2bbaeab9ad6b7adab1ad2b3acaadac2afabaa9ab2abaaaa6aa2a7a8aa5a92a3a7ea1a829ca7a9da629ba6a99a5297a5a95a4293a4a91a328fa3a8da228ba2a89a1287a1a85a0283a0a81)) (.l 0x701bf6e9bd6f1bb6d9b96e1b76c9b56d1b36bdb16c1ac6b9ad6a1ab6a9a9691a7699a5681a3689a16719f6799d6619b66999651976599564193649916318f6398d6258b629866218760985611835f981))) (.b (.b (.b (.l 0x1f07f1f87d1e47b1e8761e0771c8751d0731b8711c06f1a86d1b06b198691a06718c6519060188611705f1785d1605b16859150571585514053148511304f1384d1204b1284911047118451004310841) (.l 0x9f27f9fa7d9e67b9ea769e2779ca759d2739ba719c26f9aa6d9b26b99e699a26399a659926098a619725f97a5d9625b96a599525795a559425394a519324f93a4d9224b92a499124791a459024390a41)) (.l 0x6017f5e97d5f17b5dd795e1745d9755c1735c9715b16f5b96d5a16b5a969591675996558163589615715f5795d5615b56959551575595554153549515354f5394a5314b519495214750945511434f941)) (.b (.b (.l 0x3f0ff3f8fd3e0fb3e8f93d0f73d8f53c0f33c8f13b0ef3b8ed3a0eb3a8e9390e7398e5380e3388e1370df378dd364db368d6360d7348d5350d3338d1340cf328cd330cb318c9320c730cc5310bf308c1) (.l 0xbf6ffbfafabf2fbbdaf9be2f7bcaf5bd2f3bbaf1bc2efbaeedbb2e8baae9b92e7b9ae5b82e3b8ae1b72dfb7addb62dbb6ad9b52d7b5ad5b42d3b4ad1b32cfb3acdb22cbb2ac9b12c7b1ac5b02c3b0ac1)) (.l 0x801ff7e9fd7f1fb7d9f97e1f77c9f57d1f37bdf17c1ec7b9ed7a1eb7a9e9791e7799e5781e3789e1771df779dd761db769d9751d7759d5741d3749d1731cf739cd721cb729c9715c7719c2711c36f9c1))))
def rotN (i : ℕ) := (chunk rotTab (i/64) >>> (10*(i%64))) % 1024
def rinvTab : B := (.b (.b (.b (.b (.l 0xf83d0f03f0e8390e03b0d8350d0370c8310c0330b82d0b02f0a8290a02b098250902708821080230781d07c1b0681c060170581905013048150400f0440d0300e028090200b01805010070080100003) (.l 0x8fa3d8fe3b8ea398f2378da388d2338ca358c22f8ba318b22b8aa2d8a2278a6258922688a218822387a1d8721f86a198621b85a158521784a118421383a0d8320f82a098220b81a058120780a0180dff)) (.b (.l 0x4f9414f13b4e93d4e1374e5354d1364c9314c1334b92d4b12f4a9294a12b499254912748921481234791d4711f469194611b45915451174491144d0f439104310b4290d4210741909411034150140102) (.l 0xc2b09c230bc1b05c1307c0b01c0303))) (.b (.b (.l 0x308bd2f0be2e8b92e0bb2d8b52d0b72c8b12c0b32b8ad2b0af2a8a92a0ab298a5290a7288a1280a32789d27c9b26899270972589825093248952408f2448d2308e228892208b21885210872088120083) (.l 0xafabdaf2bfaeab9ae2bbadab5adeb3acab1ad2afabaadac2abaaaa9ab2a7a9aa8a92a3a8aa5a829fa869da729ea6a99a629ba5a95a5297a4a91a4293a3a8da328fa2a89a228ba1a85a1287a0a81a0283)) (.l 0x6f9c16f1bb6e9bd6e1b76d9b96d1b36c9b56c1af6c5ad6b1ae6a9a96a1ab699a5691a7689a1681a36799d6719f669996619b659956519764991641936398d6318f6298962d876198861183609856017f))) (.b (.b (.b (.l 0x1f87d1f07f1e8791ec771d8781d0731c8751c06f1b8711b06b1a86d1a067198691906319461180621785d1705f168591605b158551505714851140531384d1304f128491204b11845110471084110043) (.l 0x9fa7d9f27f9ea799ee779da789d2739ca759c26f9ba719b26b9aa6d9a2679a6659926399a619826297a5d9725f96a599625b95a559525794a519425393a4d9324f92a499224b91a459124790a4190243)) (.l 0x5f9815f17b5e97d5e1775e5755d1765c9715c1735b96d5b16f5a9695a16b599655916758961581635795d5715f569595615b559555515754951541535394d53d4b5294c521475194951143509455013f)) (.b (.b (.l 0x3f8fd3f0ff3e8f93e0fb3d8f53d0f73c8f13c0f33b8ed3b0ef3a8e93a0eb398e5390e7388e1380e3378dd370df368d936cd7358d8350d3348d5340cf338d1330cb328cd320c7318c9310c3314c1300bf) (.l 0xbfafdbfefbbeafcbe2f7bdaf9bd2f3bcaf5bc2efbbaf1bb2ebbb6e9ba2eab9ae5b92e7b8ae1b82e3b7addb72dfb6ad9b62dbb5ad5b52d7b4ad1b42d3b3acdb32cfb2ac9b22cbb1ac5b12c7b0ac1b02c3)) (.l 0x7fa007f1fb7e9fd7e1f77d9f97d1f37c9f57c1ef7c5ed7b1ee7a9e97a1eb799e5791e7789e1781e3779dd771df769d9761db759d5751d7749d1741d3739cd731cf729c9721cb719c571dc3709c4701bf))))
def rinvN (i : ℕ) := (chunk rinvTab (i/64) >>> (10*(i%64))) % 1024
def localVTab : B := (.b (.b (.b (.b (.l 0xe4e4e4e4e4e4e4e4924e4e4924e4e4e4) (.l 0x93924e4e4e4924e4e4e4e4e4e4e4e492)) (.b (.l 0x4e4924e4e4e4e4e4e4e4e4924e4e4924) (.l 0xe4e4e4))) (.b (.b (.l 0x24e4e4e4e4e4e4e493924e4924e4e4e4) (.l 0xe4e4939393924e4924e4e4e4e4e4e4e4)) (.l 0x4e4e4e4924e4e4e4e4e4e4e4e4924e4e))) (.b (.b (.b (.l 0xe4924e4e4e4e4924e4e4e4e4e4e4e4e4) (.l 0xe4924e4e4e493924e4e4e4e4e4e4e4e4)) (.l 0x4e4924e4e4e4e4e4e4e4e4e4924e4e4e)) (.b (.b (.l 0xe4e4e4e4e4e4e4e4e4924e4e4e4e4939) (.l 0x924e4e4e4924e4e4e4e4e4e4e4e4e4e4)) (.l 0x4e4e4e4924e4e4e4e4e4e4e4e4e4924e))))
def localVN (i : ℕ) := (chunk localVTab (i/64) >>> (2*(i%64))) % 4
def offsetVTab : B := (.b (.b (.l 0x3b0e8390e0370d9358d2338ca318c32fcbc2e0b42c0ac2a0a42809d264962488f23088210801f0791d8721b86a198631805c160541404c120441003c0e0340c02c0a0240801d068160480f0300801000) (.l 0xb32c8b12c0af2b8ad6b1ab6a9a9aa2a7e9ca6294a428ca2284a027c9e6769ca6e9aa6798e60972589525093248912408f6398da328ba2a89e248821c862148420c82204805fe7e9f67c9ef7b1e8791e0)) (.b (.l 0x771d8751d0731c8715c26f9ba6d9b26bdac6a1a46819c661946418c625866097e5e9775d1705b1685916057158551505354a519424f93a4dd344c12c4a1244811c461144450e4290640d003f0f83d0f0) (.l 0xc2304c02fdbeaf6bcaeebaee8b92e0b72d8b52d0)))
def offsetVN (i : ℕ) := (chunk offsetVTab (i/64) >>> (10*(i%64))) % 1024
def degreeTab : B := (.b (.b (.l 0x9248dc9238e49248e38dc9237248dc924924924923723724) (.l 0x92491c91c6e492491b9238e492491c7246e492491b923724)) (.b (.l 0x92491b9246e492491b92372492491b9246e492491b91b924) (.l 0x9237246e4924)))
def degreeN (i : ℕ) := (chunk degreeTab (i/64) >>> (3*(i%64))) % 8
def faceTab : B := (.b (.b (.b (.b (.l 0xc1615030314130b0b1312060611100a090a100f05090f0807080f0e04070e0d040c03030b06060a090505080704030004030602020605010001050403020100) (.l 0x848f038382818e81038e8072838d7f808d8c8a707f8b708a2424897575887d7e7d8887737386857c7c858403727b8283827b03817a72807f70797a7f78702477)) (.b (.l 0x5554394753523952243e2451463e504545504f3c3c4e4d44444d4c0343034b4a3b434a49423b4847414247394039243f243e3d3e46333346453c3c440303433b) (.l 0x24b6b7b5b5b7b4acb6aab4b7))) (.b (.b (.l 0x2b182435212a2b3429213332293231032803302f282f2e2027202d2c26272c1e251e2423182b2a22241817232a212129030328201220272612261e1f101e251d) (.l 0xa3aba28fa2a8a0a1a0a8039b9fa9aaa99f8e9e9e9d9ca89c03a8a68c9ba78ca62424a59191a4999a99a4a38fa2a1988f98a1a0039b978e9f9e8e969d9d96039c)) (.l 0x6672645667716364717054636f6e546e24246d5962596c61616c6b57576a696060696803565f65675f0366655e5664635d5e63545c54245b2459505a5b595859))) (.b (.b (.b (.l 0x1c1d25240f1c240f241b1a1b2422171918230e1a2218151617211521030320141314201206121f11111f1e10101d1c0f0e0f1b1a040d1917190d0e180c041716) (.l 0x8c95979b948c242491939293918890919a869a998f868f98039795838e8e03968c8d8395948b7f8c8a8b942489249392899288758891908787908673868f8485)) (.l 0x624e4e62615757600356035f5d49565e55495d545347545c52535c2451245b5a3e515a504f5059583c4f584e4d4e574c4c57034b03564a4b56493b4955484748)) (.b (.b (.l 0x2e3b42413a2e41392c394038373840242b363f3e3635243f342b3e3d21343d333132333c313c0330033b2f303b2e202e3a2d2d3a392c2c38371e1e3724183536) (.l 0x24aab624b5acb4b2b3acb4b1a8b2aab0b1b424afaa24acaeadaeaca4acb3a2abb3b2a8a2aaa99eb0b1b09ea8afa79baaa6a7af2424aeada5a5ada491a4acaba3)) (.l 0x24757677756c74757e6a7e7d736a737c0372037b7967727a716779706f6370786e6f78246d247776596d766c6c75746b6b746a57696a73686873036603726765))))
def faceN (i : ℕ) := (chunk faceTab (i/64) >>> (8*(i%64))) % 256
def localFTab : B := (.b (.b (.b (.b (.l 0x800039000410800031400410420020c20410420010820001400a50021800021000010421a6041080041042000000000) (.l 0x804010421815c004410108200004310010039c00314104208000314004108000f0c2080001600045001082080085341)) (.b (.l 0xc400110020388008504108000314004108000905e0010c20000450010820020851c18c20860420c000218021f002) (.l 0x5420810810c4043100))) (.b (.b (.l 0x439400c21000450010800060610010800030450010820020851011400429820c20021801620020860010c00420c6041) (.l 0x800441020420814c2082000043101042181500043100100459003141042080003001045080012041100002082001540)) (.l 0x800441010820000c40011002df00308504108000314004108000c0c208005b0000450010820020852818020c2081086))) (.b (.b (.b (.l 0x420031020850410420010811800c20010421010801230410820011040410800021000030860000c2081001100044001) (.l 0x8208008541a0810820430860420000831804400421415800420c00410c608200f05b001080084100041080044101042)) (.l 0x420c00021802c2700042180083001043181082009061001102002044001102001084041080281741082001104041082)) (.b (.b (.l 0x860010830010c60410820060820810419000430011020010421010801c1801082001104041080002100043100144080) (.l 0x5040160030810850411020810804c21570810820431810820000c30410c20000850410c6082012600041080084100041)) (.l 0x74208204308604200008318038264004218008300104318108200c05e001102002100041080044084041080341681041))))
def localFN (i : ℕ) := (chunk localFTab (i/64) >>> (6*(i%64))) % 64
def offsetFTab : B := (.b (.b (.l 0x50d3c4e5324ad284851e46d18455124350a41d04404fc3e4f43bcec3a4e638ce0374b62ccb02a4a227c982549223c8c224821f47a1dc741c46c1a464174581545213c4c1244610c3c0dc300240600c00) (.l 0xc2706c0efebeef8bd6f2bbeecba6e2b7ed8b56ceb2ec8b16c0af6b8ad6b2abeaaa9ea4a7e9ca6696a4e90a368aa1e849f67a9ce6c9a66297e5c966549464c926469063e8ee38)) (.l 0x8ce308b62a89e248861e86e188460e81e007f5f67cdf07b5e8795e0775da755d273dcc71dc4705be6edb86d5b26bdac695a266d946458a61d846057c5e5745c56e5ad6858d6056d585555253d4c52546))
def offsetFN (i : ℕ) := (chunk offsetFTab (i/64) >>> (10*(i%64))) % 1024
def faceDTab : B := (.b (.b (.b (.b (.l 0xd01a0340a0542b058090140f07c4212c23048040381c0ec62238ae35d024894b5d59670ded8363798681a9eb5a32678f6147bdc5671775352440cd92c08f18c3c0741100c0b03002018080041001c00) (.l 0x8ee0f8ea38832308d6098ae598c608812207ddf587e217d217861f084a0e7b20582de8819eb79603781dd7f200765fd761d57e223932247f9fb749f9745ce7c61b9121c7cdc9719e982a3484dee709be)) (.b (.l 0x4d90e3b0e5434e4385054ad574b106370da3f91a5151f400d634cfb33ccc3d9124e53d450f832cf23d0c83ccc7310ee3acc0304ea2f0e239cb837509428e02d4de2d0b236cdf2c4d4360ad354ac2a8d0) (.l 0xc2706c030ac0efdc1f08bef01c16f9))) (.b (.b (.l 0x59137444f030c9d1f0791dc732509c1b8981c86b244b638cbb248661908a298d12a08c1845d2105915882278c5318a0214551f8801487a1fc511d0761346c1d44c1247011c6f26cc22f8961a84419c95) (.l 0xafec0a56bbb72e1af693ae292a3ab7ae68daceafa22adb66d5ab287a12aba0eaaaa280a8ed1ad28b9f2989be6da5e999b28fa46689f68a99a85a0a609fa659727b96e559d276946759424e9c29bb129c)) (.l 0x68178669975d18e64d7063d735b58b5a16560d88585845815d601aa75dac6198256581561555e5a3731a45e95153971649bc66d76529475bd434fd69629b16d58c5b13e5996b4ed674e938579634d15a))) (.b (.b (.b (.l 0x1c448104681003e194690f45e1803a17c390d85a21c8b1703515c580c85320c540c42d138781ec500b029094451b44f09021128460803f10c1e0dc3806c2e0c0180a82f05c260a0140882704c190cc5b) (.l 0x9de7392a71926469a690af2949ae428fa3998e89aba8698a3697a328be589eaa1a927f97e2e95a5a8aa578b62893e538964b9ca4d88a1e91e48876439aa6e9161a9021985a3f906158ce5d9923c84211)) (.l 0x6155c4c52e5595b4b5525f57e5512a54d294994f541255214c485494811d5116e5c94647140509194f16a505184553342d084bd3041d274a104479234051646cfd45cfc3e5133d4f13b5103a10c4c95f)) (.b (.b (.l 0x3e8ff348a9334ce294c93dcca290a12e4e63bcbf268ba264932ccb7240ab2bc8d288a7224a32208627c811f4972f4e943d35589876b9da7fe2694a78a7acbbaafcc2effbb6cca7e7995227805dc6bd89) (.l 0xbd6eebdee2b7ef2be2debbef4b5ed8bc2d6bb2d3b36e6ba2cab9ec9b1ae3bdb04beae9b96c2b82c1afad0baefec0af1b6eb1acadaac2a9b52f3b76baadaa6b3ad2a8acfa96a0b1ec8a76c3b92c5a6a96)) (.l 0x79dba6dde180a298b207791b6779e36cddf6c9b0759db6b5d37e9d46a5a673dd0695ca7c9f6735a272da1679c77219d6ede67a9c1661bf71195665c0651b86f5916d1e26e590635ab5fd7c69da85ed9f))))
def faceDN (i : ℕ) := (chunk faceDTab (i/64) >>> (10*(i%64))) % 1024
def sizeTab : B := (.b (.b (.l 0xc70c71c31c30c30c31430c30c50c51430c30c30e70c31c70c70c30c30c71430c30c50c51c50c30c30c30c71479c30c3) (.l 0xc30c50c30c30c30c70c70c70c30c50c50c30c50c31430c30c30c30c31c31c70c70c30c50c50c31430c3)) (.l 0x1430c30c30c30c31c31c70c70c30c50c50c31430c31430c30c30c30c31c31c70c70c30c50c50c30c31431430c30c30c3))
def sizeN (i : ℕ) := (chunk sizeTab (i/64) >>> (6*(i%64))) % 64
def parentDTab : B := (.b (.b (.l 0x2fcbc2e0b52c4b02b4a9294a42809d268962489023c8d230892147c1b86a198631845c15452144501344c11c440f43c0e8350c8310b02408c200781d06c1a06017050130481103409010030080100000) (.l 0xa7e9da6a95a4e8da328ba1a83a027f9e6779b26b9a26799a629825f9525192a4590a3d8f2368ba2a89e2588a1d86a158520f8320982207805fe7d1f37c1ef7b9ec7a1e4771d9749cd725c5709c16d9b3)) (.b (.l 0x6bdad6a5a56899d67195651916418c625865ed7a5e1775d9745c16c59161565545454d529464f93b4dd344c52d4a9254912147119461144450e41d0641103405003f4f83c0e8380dc364d6348cb320c3) (.l 0xbeef9bc6edba6deb5ed6b32cab0abdaeab0ab2a2)))
def parentDN (i : ℕ) := (chunk parentDTab (i/64) >>> (10*(i%64))) % 1024
end PccRacer
namespace PccRacer

def walkN {X : Type} (f : X → X) (x : X) : ℕ → X
  | 0 => x
  | n+1 => f (walkN f x n)

theorem orbit_labels {D A L : Type} [Finite A] (p : Equiv.Perm A) (e : D ≃ A)
    (s : D → D) (lab : D → L) (rep : L → D) (steps : D → ℕ)
    (act : ∀ d, p (e d) = e (s d)) (keep : ∀ d, lab (s d) = lab d)
    (hit : ∀ d, walkN s (rep (lab d)) (steps d) = d) (x y : D) :
    p.SameCycle (e x) (e y) ↔ lab x = lab y := by
  have pw (d : D) (n : ℕ) : (p^n) (e d) = e (walkN s d n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,act]; rfl
  have stable (d : D) (n : ℕ) : lab (walkN s d n) = lab d := by
    induction n with
    | zero => rfl
    | succ n ih => exact (keep _).trans ih
  have goes (d : D) : p.SameCycle (e (rep (lab d))) (e d) :=
    ⟨((steps d : ℕ) : ℤ),by rw [zpow_natCast,pw,hit]⟩
  constructor
  · intro h
    obtain ⟨n,_,hn⟩ := h.exists_pow_eq'
    rw [pw] at hn
    rw [←e.injective hn]
    exact (stable _ _).symm
  · intro h
    have g := goes x
    rw [h] at g
    exact g.symm.trans (goes y)

def fiber {D L : Type} (lab : D → L) (size : L → ℕ) (pos : D → ℕ) (place : L → ℕ → D)
    (back : ∀ d, pos d < size (lab d) ∧ place (lab d) (pos d) = d)
    (front : ∀ l i, i<size l → lab (place l i)=l ∧ pos (place l i)=i)
    (l : L) : Fin (size l) ≃ {d : D // lab d=l} where
  toFun i := ⟨place l i,(front l i i.isLt).1⟩
  invFun d := ⟨pos d, by simpa only [←d.property] using (back d.val).1⟩
  left_inv i := Fin.ext (front l i i.isLt).2
  right_inv d := Subtype.ext (by simpa only [← d.property] using (back d.val).2)

def fiberTransport {D A L : Type} (e : D ≃ A) (lab : D → L) (l : L) :
    {d : D // lab d=l} ≃ {a : A // lab (e.symm a)=l} where
  toFun d := ⟨e d,by simpa using d.property⟩
  invFun a := ⟨e.symm a,a.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

def changePred {A : Type} {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    Subtype P ≃ Subtype Q where
  toFun a := ⟨a,(h a).mp a.property⟩
  invFun a := ⟨a,(h a).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def quotLabels {A L : Type} (R : A → A → Prop) (lab : A → L) (rep : L → A)
    (h : ∀ x y, R x y ↔ lab x=lab y) (hr : ∀ l, lab (rep l)=l) :
    Quot R ≃ L where
  toFun := Quot.lift lab (fun x y r => (h x y).mp r)
  invFun l := Quot.mk R (rep l)
  left_inv q := Quot.inductionOn q (fun x => Quot.sound ((h _ _).mpr (hr _)))
  right_inv := hr
end PccRacer
namespace PccRacer
abbrev V := Fin 208
abbrev D := Fin 780
abbrev F := Fin 184

def vn (n : ℕ) : V := ⟨n%208,Nat.mod_lt _ (by decide)⟩
def dn (n : ℕ) : D := ⟨n%780,Nat.mod_lt _ (by decide)⟩
def fnn (n : ℕ) : F := ⟨n%184,Nat.mod_lt _ (by decide)⟩
def src (d : D) := vn (srcN d)
def dst (d : D) := vn (dstN d)
def rev (d : D) := dn (revN d)
def rot (d : D) := dn (rotN d)
def prev (d : D) := dn (rinvN d)
def face (d : D) := fnn (faceN d)
def vsize (v : V) := degreeN v
def fsize (f : F) := sizeN f
def vpos (d : D) := localVN d
def fpos (d : D) := localFN d
def vplace (v : V) (i : ℕ) := dn (offsetVN v+i)
def fplace (f : F) (i : ℕ) := dn (faceDN (offsetFN f+i))
def parentD (v : V) := dn (parentDN v)
def fstep (d : D) := rot (rev d)
def pick (v w : V) := if dst (vplace v 0)=w then vplace v 0 else
  if dst (vplace v 1)=w then vplace v 1 else if dst (vplace v 2)=w then vplace v 2 else vplace v 3

set_option maxRecDepth 12000 in
theorem endpoints : ∀ d : D, src d ≠ dst d ∧ src (rev d)=dst d ∧ dst (rev d)=src d ∧ pick (src d) (dst d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem permutations : ∀ d : D, prev (rot d)=d ∧ rot (prev d)=d ∧ src (rot d)=src d ∧ face (fstep d)=face d := by decide +kernel
set_option maxRecDepth 12000 in
theorem vback : ∀ d : D, vpos d<vsize (src d) ∧ vplace (src d) (vpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem fback : ∀ d : D, fpos d<fsize (face d) ∧ fplace (face d) (fpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem verts : ∀ v : V, 3≤vsize v ∧ ∀ i : Fin (vsize v), src (vplace v i)=v ∧ vpos (vplace v i)=i := by decide +kernel
set_option maxRecDepth 12000 in
theorem faces : ∀ f : F, 3≤fsize f ∧ ∀ i : Fin (fsize f), face (fplace f i)=f ∧ fpos (fplace f i)=i := by decide +kernel
set_option maxRecDepth 12000 in
theorem vhit : ∀ d : D, walkN rot (vplace (src d) 0) (vpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem fhit : ∀ d : D, walkN fstep (fplace (face d) 0) (fpos d)=d := by decide +kernel
set_option maxRecDepth 12000 in
theorem parents : ∀ v : V, v ≠ 0 → dst (parentD v)=v ∧ src (parentD v)<v := by decide +kernel
set_option maxRecDepth 12000 in
theorem curve : ∀ v : V, (0 : ℚ) < 1-(vsize v : ℚ)/2 +
    ∑ i : Fin (vsize v), ((fsize (face (vplace v i)) : ℚ))⁻¹ := by decide +kernel

def G : SimpleGraph V where
  Adj v w := ∃ d : D, src d=v ∧ dst d=w
  symm := ⟨by
    rintro a b ⟨d,rfl,rfl⟩
    exact ⟨rev d,(endpoints d).2.1,(endpoints d).2.2.1⟩⟩
  loopless := ⟨by rintro v ⟨d,h1,h2⟩; exact (endpoints d).1 (h1.trans h2.symm)⟩

def E : D ≃ G.Dart where
  toFun d := ⟨(src d,dst d),⟨d,rfl,rfl⟩⟩
  invFun d := pick d.fst d.snd
  left_inv d := (endpoints d).2.2.2
  right_inv d := by
    apply SimpleGraph.Dart.ext
    obtain ⟨i,hs,ht⟩ := d.adj
    change (src (pick d.fst d.snd),dst (pick d.fst d.snd)) = d.toProd
    rw [←hs,←ht,(endpoints i).2.2.2,hs,ht]

instance : Finite G.Dart := Finite.of_equiv D E

theorem srcE (d : D) : (E d).fst = src d := rfl
theorem dstE (d : D) : (E d).snd = dst d := rfl
theorem srcS (d : G.Dart) : src (E.symm d) = d.fst := by rw [←srcE,E.apply_symm_apply]
theorem revE (d : D) : (E d).symm = E (rev d) := by
  apply SimpleGraph.Dart.ext
  change (dst d,src d) = (src (rev d),dst (rev d))
  rw [(endpoints d).2.1,(endpoints d).2.2.1]

def rotD : Equiv.Perm D := ⟨rot,prev,fun d => (permutations d).1,fun d => (permutations d).2.1⟩
def rotation : Equiv.Perm G.Dart := (E.symm.trans rotD).trans E

theorem action (d : D) : rotation (E d) = E (rot d) := by simp [rotation,rotD]
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
theorem faction (d : D) : faceSuccessor rotation (E d) = E (fstep d) := by
  change rotation (E d).symm = E (rot (rev d))
  rw [revE,action]

theorem vOrbit (a b : G.Dart) : rotation.SameCycle a b ↔ a.fst=b.fst := by
  obtain ⟨x,rfl⟩ := E.surjective a
  obtain ⟨y,rfl⟩ := E.surjective b
  exact orbit_labels rotation E rot src (fun v => vplace v 0) vpos action (fun d => (permutations d).2.2.1) vhit x y

theorem fOrbit (a b : G.Dart) : (faceSuccessor rotation).SameCycle a b ↔ face (E.symm a)=face (E.symm b) := by
  obtain ⟨x,rfl⟩ := E.surjective a
  obtain ⟨y,rfl⟩ := E.surjective b
  simp only [Equiv.symm_apply_apply]
  exact orbit_labels _ E fstep face (fun f => fplace f 0) fpos faction (fun d => (permutations d).2.2.2) fhit x y
end PccRacer
namespace PccRacer
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

def vFiber (v : V) := fiber src vsize vpos vplace vback
  (fun w i h => (verts w).2 ⟨i,h⟩) v

def fFiber (f : F) := fiber face fsize fpos fplace fback
  (fun w i h => (faces w).2 ⟨i,h⟩) f

def incident (v : V) : Fin (vsize v) ≃ {d : G.Dart // d.fst=v} :=
  ((vFiber v).trans (fiberTransport E src v)).trans
    (changePred (fun d => by rw [srcS]))

def neighbors (v : V) : {d : G.Dart // d.fst=v} ≃ G.neighborSet v where
  toFun d := ⟨d.val.snd,(congrArg (fun x : V => G.Adj x d.val.snd) d.property).mp d.val.adj⟩
  invFun w := ⟨⟨(v,w.val),w.property⟩,rfl⟩
  left_inv d := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.property.symm rfl))
  right_inv _ := rfl

theorem degree_card (v : V) : Nat.card (G.neighborSet v)=vsize v := by
  rw [←Nat.card_congr ((incident v).trans (neighbors v)),Nat.card_fin]

theorem face_card (d : G.Dart) : faceSize rotation d = fsize (face (E.symm d)) := by
  let f := face (E.symm d)
  let e := ((fFiber f).trans (fiberTransport E face f)).trans
    (changePred (Q:=fun b => (faceSuccessor rotation).SameCycle d b)
      (fun b => (Eq.comm.trans (fOrbit d b).symm)))
  unfold faceSize
  rw [←Nat.card_congr e,Nat.card_fin]

theorem euler : 208 + Nat.card (Quot (faceSuccessor rotation).SameCycle) = Nat.card G.edgeSet+2 := by
  classical
  let e := quotLabels (faceSuccessor rotation).SameCycle (fun d => face (E.symm d))
    (fun f => E (fplace f 0)) fOrbit (fun f => by
      rw [Equiv.symm_apply_apply]
      exact ((faces f).2 ⟨0,by have := (faces f).1; omega⟩).1)
  have qcard := Nat.card_congr e
  have dcard : Fintype.card G.Dart = 780 := by simpa using Fintype.card_congr E.symm
  have ec := G.dart_card_eq_twice_card_edges
  rw [dcard,←G.card_edgeSet] at ec
  rw [qcard,Nat.card_fin,Nat.card_eq_fintype_card]
  omega

theorem connected : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0,?_⟩
  have reach (n : ℕ) (hn : n<208) : G.Reachable 0 (⟨n,hn⟩ : V) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let v : V := ⟨n,hn⟩
      by_cases h : v=0
      · change G.Reachable 0 v
        rw [h]
      · have ⟨hd,lt⟩ := parents v h
        have edge : G.Adj (src (parentD v)) v := ⟨parentD v,rfl,hd⟩
        exact (ih _ lt (src (parentD v)).isLt).trans edge.reachable
  exact fun v => reach v.val v.isLt

theorem positive (v : V) : 0 < curvature rotation v := by
  classical
  unfold curvature
  rw [degree_card]
  have sm :
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst=v), (faceSize rotation d : ℚ)⁻¹) =
      ∑ d : {d : G.Dart // d.fst=v}, (faceSize rotation d.val : ℚ)⁻¹ := by
    exact Finset.sum_subtype _ (by simp) _
  rw [sm,← (incident v).sum_comp]
  have h (i : Fin (vsize v)) : ((incident v) i).val = E (vplace v i) := rfl
  simpa only [h,face_card,Equiv.symm_apply_apply] using (curve v)

end PccRacer
namespace PccRacer
open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature

def antiNeighbors (v : Fin 208) : Finset (Fin 208) :=
  Finset.univ.filter (fun w => v ≠ w ∧ ((w-v).val≤2 ∨ (v-w).val≤2))

set_option maxRecDepth 12000 in
theorem antiCheck : ∀ v : Fin 208, (antiNeighbors v).card=4 := by decide +kernel

theorem antiCard (v : Fin 208) : Nat.card ((antiprismGraph 104).neighborSet v)=4 := by
  classical
  have he : (antiprismGraph 104).neighborSet v = (↑(antiNeighbors v) : Set (Fin 208)) := by
    ext w
    simp [antiNeighbors,SimpleGraph.neighborSet,antiprismGraph,SimpleGraph.fromRel_adj]
  rw [he]
  change Nat.card (antiNeighbors v) = 4
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact antiCheck v

theorem topDeg : ∀ t : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree t = 1 := by decide +kernel

theorem prismCard (w : Fin 104 × Fin 2) :
    Nat.card (((SimpleGraph.cycleGraph 104).boxProd (⊤ : SimpleGraph (Fin 2))).neighborSet w)=3 := by
  classical
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,SimpleGraph.degree_boxProd]
  have h : (SimpleGraph.cycleGraph 104).degree w.1=2 := SimpleGraph.cycleGraph_degree_three_le (n:=101)
  have h' := topDeg w.2
  omega

theorem exceptional (k : ℕ) (_ : 3≤k) :
    ¬ Nonempty (G ≃g (SimpleGraph.cycleGraph k).boxProd (⊤ : SimpleGraph (Fin 2))) ∧
    ¬ Nonempty (G ≃g antiprismGraph k) := by
  constructor
  · rintro ⟨e⟩
    have card := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin,Fintype.card_prod] at card
    obtain rfl : k=104 := by omega
    have hh := Nat.card_congr (e.mapNeighborSet (0 : V))
    rw [degree_card,prismCard,show vsize 0=4 by decide +kernel] at hh
    contradiction
  · rintro ⟨e⟩
    have card := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at card
    obtain rfl : k=104 := by omega
    have hh := Nat.card_congr (e.mapNeighborSet (3 : V))
    rw [degree_card,antiCard,show vsize 3=3 by decide +kernel] at hh
    contradiction

theorem pcc : IsPCC G := by
  refine ⟨connected,fun v => ?_,exceptional,rotation,vOrbit,euler,fun d => ?_,positive⟩
  · rw [degree_card]; exact (verts v).1
  · rw [face_card]; exact (faces _).1
end PccRacer
theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H1 := ⟨PccRacer.G,PccRacer.pcc⟩
