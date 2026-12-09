import CoupledFeeTape
import CoupledFeeReceipt
import CoupledFeeBase

namespace OppermannP2.CoupledFee.CoupledProductionFee6400

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6400.bin" 6128
def fee := prices.fee 6128

private def amounts : Array ℕ := #[15052230134481226316343, 14293702787974071079333, 13577515760009885380736, 12897147978285612371593, 12250698023493212410871, 11636305476266067446541, 11054995129843117217092, 10499570521824681789645, 9963395943657837259008, 9439850416378533334515, 8933873764618957395805, 8441138711357659262405, 7932409007478741473023, 7413144607154349475337, 6867127702016397873137, 6313508479348640007788, 5696446801747320483382, 4928999328541956763358, 4317662571471757117051, 3591011621618919568987, 2959465933088973365402, 1928261599564165984288, 637535665790170998102]

private theorem packets :
    (List.range (packetCount 6128)).all (packetCheck prices 6128 amounts) = true :=
  seedFeeCheck% "row 6400 centered tail packets"

private theorem headPaid : headTotal fee = 236498456482 :=
  seedFeeCheck% "row 6400 head payment"

private theorem tailPaid : tailTotal 6128 amounts = 190625997966012254373742 :=
  seedFeeCheck% "row 6400 aggregate tail payment"

theorem receipt : RowReceipt 6400 6528 498589537368 427124454449 5886414332 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=190625997967) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6400


namespace OppermannP2.CoupledFee.CoupledProductionFee6400
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (498589537368:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6400-1)) :=
  base_of_available (lo:=6400) (base:=498589537368) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6400

namespace OppermannP2.CoupledFee.CoupledProductionFee6528

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6528.bin" 6256
def fee := prices.fee 6256

private def amounts : Array ℕ := #[14925354481306715112603, 14187721256674177142566, 13491985768961066956964, 12832940486627609866155, 12204936474076141652634, 11606371149765613568427, 11036304636527903592772, 10495461404621620746343, 9977681470193048015557, 9476550638299754766763, 8986189809072062318321, 8511254062051329035764, 8047898301697747252620, 7568229435745254811305, 7077596503314894700202, 6560483767268255849436, 6035281485651266851148, 5448547641808187254225, 4717126335771029656810, 4134243711127010206210, 3440194021401262914525, 2836542118231094776211, 1848997037253771591858, 611559426267900911944]

private theorem packets :
    (List.range (packetCount 6256)).all (packetCheck prices 6256 amounts) = true :=
  seedFeeCheck% "row 6528 centered tail packets"

private theorem headPaid : headTotal fee = 233464479674 :=
  seedFeeCheck% "row 6528 head payment"

private theorem tailPaid : tailTotal 6256 amounts = 196059451423714719551363 :=
  seedFeeCheck% "row 6528 aggregate tail payment"

theorem receipt : RowReceipt 6528 6656 500189792209 429523931098 6213334824 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=196059451424) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6528


namespace OppermannP2.CoupledFee.CoupledProductionFee6528
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (500189792209:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6528-1)) :=
  base_of_available (lo:=6528) (base:=500189792209) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6528

namespace OppermannP2.CoupledFee.CoupledProductionFee6656

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6656.bin" 6384
def fee := prices.fee 6384

private def amounts : Array ℕ := #[14792388217923699812551, 14074025221724148820904, 13397558171108578350009, 12757442996870820491558, 12149261252056984993326, 11567869550840184074962, 11012524379187888088359, 10482110618011779858772, 9977954170603459765365, 9494119788905855261267, 9024905234126058101972, 8564683028464786186070, 8118147863458099518624, 7681637217126912272209, 7228692449248803354465, 6764390556381462303533, 6273998655938116198541, 5775078700479197026202, 5216523034517678193226, 4518634973340923213395, 3962283131601747493546, 3298681350855339110634, 2721125852169769602225, 1774517345352624181458, 587143281031991148225]

private theorem packets :
    (List.range (packetCount 6384)).all (packetCheck prices 6384 amounts) = true :=
  seedFeeCheck% "row 6656 centered tail packets"

private theorem headPaid : headTotal fee = 230515801843 :=
  seedFeeCheck% "row 6656 head payment"

private theorem tailPaid : tailTotal 6384 amounts = 201215697041326907421398 :=
  seedFeeCheck% "row 6656 aggregate tail payment"

theorem receipt : RowReceipt 6656 6784 501527842851 431731498885 6457659060 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=201215697042) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6656


namespace OppermannP2.CoupledFee.CoupledProductionFee6656
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (501527842851:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6656-1)) :=
  base_of_available (lo:=6656) (base:=501527842851) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6656

namespace OppermannP2.CoupledFee.CoupledProductionFee6784

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6784.bin" 6512
def fee := prices.fee 6512

private def amounts : Array ℕ := #[14654161855207131550541, 13954253870913556368608, 13295539913436735627865, 12673252568098056122732, 12082643312967256137372, 11519744228857198152480, 10980407415592149178313, 10463735688186683888094, 9969269944305285132215, 9498201042435644521219, 9045274618482807944472, 8605045062817943265484, 8172395207782622708302, 7751810929695341186119, 7339964990177219029831, 6911586027036281432419, 6471605117402644762260, 6005918218247489403181, 5531387822195666539460, 4999023936254344978865, 4332431390320979590666, 3800836191837234811314, 3165731499700079255254, 2612612634913019700745, 1704453111717309530721, 564158322817102942760]

private theorem packets :
    (List.range (packetCount 6512)).all (packetCheck prices 6512 amounts) = true :=
  seedFeeCheck% "row 6784 centered tail packets"

private theorem headPaid : headTotal fee = 227664581856 :=
  seedFeeCheck% "row 6784 head payment"

private theorem tailPaid : tailTotal 6512 amounts = 206105444921397783761292 :=
  seedFeeCheck% "row 6784 aggregate tail payment"

theorem receipt : RowReceipt 6784 6912 502648252841 433770026778 6871790469 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=206105444922) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6784


namespace OppermannP2.CoupledFee.CoupledProductionFee6784
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (502648252841:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6784-1)) :=
  base_of_available (lo:=6784) (base:=502648252841) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6784

namespace OppermannP2.CoupledFee.CoupledProductionFee6912

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6912.bin" 6640
def fee := prices.fee 6640

private def amounts : Array ℕ := #[14510883793756199254351, 13829203284688717627997, 13187489424911787791684, 12581611866170865303100, 12007545423013590766207, 11461016350083333596675, 10938953070139611267559, 10437257511613952914828, 9955640978349469932552, 9493605466258162655683, 9052661046497339730871, 8627804453698721180738, 8214082934942516140316, 7806627956441339854890, 7409882172488097829310, 7020693010835866867260, 6614989277230256871920, 6197478768310405438585, 5754709385217947212274, 5302827387281298137528, 4794874847868595693846, 4157512896607218938129, 3649068675974482449407, 3040661047063947898791, 2510466230585918102330, 1638456101594012527758, 542499247255840251131]

private theorem packets :
    (List.range (packetCount 6640)).all (packetCheck prices 6640 amounts) = true :=
  seedFeeCheck% "row 6912 centered tail packets"

private theorem headPaid : headTotal fee = 224894458174 :=
  seedFeeCheck% "row 6912 head payment"

private theorem tailPaid : tailTotal 6640 amounts = 210738502608879496235720 :=
  seedFeeCheck% "row 6912 aggregate tail payment"

theorem receipt : RowReceipt 6912 7040 503587593895 435632960783 7025154021 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=210738502609) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6912


namespace OppermannP2.CoupledFee.CoupledProductionFee6912
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (503587593895:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6912-1)) :=
  base_of_available (lo:=6912) (base:=503587593895) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6912

namespace OppermannP2.CoupledFee.CoupledProductionFee7040

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7040.bin" 6768
def fee := prices.fee 6768

private def amounts : Array ℕ := #[14363997448220371333094, 13699082573033596380447, 13074169340050443688323, 12484003662091169693033, 11925149990899198819190, 11394026069424470859577, 10887232308538903437522, 10401726115378298793749, 9934140691573126523881, 9484153814100721010434, 9051645224562669918407, 8638061923112096241435, 8238871057440004625406, 7849368776057782643449, 7465055928713326170425, 7090206925311340134558, 6721913693584167022985, 6337149634718607331417, 5940467022984078833366, 5518971774873535621763, 5088175401165150941907, 4602993559611416867043, 3992990297343933244258, 3506216943834445729612, 2922863323067026620192, 2414195405572372195841, 1576221557323227199915, 522062771997633380529]

private theorem packets :
    (List.range (packetCount 6768)).all (packetCheck prices 6768 amounts) = true :=
  seedFeeCheck% "row 7040 centered tail packets"

private theorem headPaid : headTotal fee = 222221852453 :=
  seedFeeCheck% "row 7040 head payment"

private theorem tailPaid : tailTotal 6768 amounts = 215125113234583115261758 :=
  seedFeeCheck% "row 7040 aggregate tail payment"

theorem receipt : RowReceipt 7040 7168 504376181109 437346965688 7153776491 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=215125113235) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7040


namespace OppermannP2.CoupledFee.CoupledProductionFee7040
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (504376181109:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7040-1)) :=
  base_of_available (lo:=7040) (base:=504376181109) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7040

namespace OppermannP2.CoupledFee.CoupledProductionFee7168

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7168.bin" 6896
def fee := prices.fee 6896

private def amounts : Array ℕ := #[14214436371484472440020, 13565266405509033827304, 12955787593653386482286, 12381158274504748450956, 11836868559073226441298, 11319897465661808981911, 10827469098633764323261, 10356255293454274984234, 9903865243640055754382, 9467061221931564257397, 9045869633597987860891, 8640184921341341409748, 8251618095492917856660, 7875875948948132666690, 7508613079661568314786, 7145557215349584692710, 6790899887252316663699, 6441889456468492171765, 6076522587938428265065, 5699160782757691124021, 5297464837462464296985, 4886318458685527104992, 4422422181318268577425, 3838051037974433022144, 3371598804228231734366, 2811781980360003391205, 2323359744635238610384, 1517465808900448611772, 502760790817294091806]

private theorem packets :
    (List.range (packetCount 6896)).all (packetCheck prices 6896 amounts) = true :=
  seedFeeCheck% "row 7168 centered tail packets"

private theorem headPaid : headTotal fee = 219658531551 :=
  seedFeeCheck% "row 7168 head payment"

private theorem tailPaid : tailTotal 6896 amounts = 219275480780736706410163 :=
  seedFeeCheck% "row 7168 aggregate tail payment"

theorem receipt : RowReceipt 7168 7296 505039069075 438934012332 7377758379 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=219275480781) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7168


namespace OppermannP2.CoupledFee.CoupledProductionFee7168
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (505039069075:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7168-1)) :=
  base_of_available (lo:=7168) (base:=505039069075) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7168

namespace OppermannP2.CoupledFee.CoupledProductionFee7296

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7296.bin" 7024
def fee := prices.fee 7024

private def amounts : Array ℕ := #[14063481181455991897632, 13428649035196395207049, 12833654228553997955223, 12273281019199548573742, 11743400395112923069690, 11239976920557435160915, 10760734198729172330733, 10302961885413430730668, 9863969791769621289446, 9441466100088390999332, 9032679509559252546127, 8637649356031902914918, 8256491195182113726333, 7890781179338431478998, 7536567097983406279634, 7189728513071723971931, 6846272874117986575210, 6510246975569140828586, 6179085048324668015360, 5831702808079274653028, 5472308883878846064711, 5089058014078837591644, 4696261519507432657819, 4252282812543471356649, 3691967142478149432407, 3244590786130996987492, 2706917861317527914755, 2237556285748804098676, 1461936361991933467162, 484509236132827029719]

private theorem packets :
    (List.range (packetCount 7024)).all (packetCheck prices 7024 amounts) = true :=
  seedFeeCheck% "row 7296 centered tail packets"

private theorem headPaid : headTotal fee = 217211092556 :=
  seedFeeCheck% "row 7296 head payment"

private theorem tailPaid : tailTotal 7024 amounts = 223200168217143634805589 :=
  seedFeeCheck% "row 7296 aggregate tail payment"

theorem receipt : RowReceipt 7296 7424 505596911604 440411260774 7462572327 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=223200168218) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7296


namespace OppermannP2.CoupledFee.CoupledProductionFee7296
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (505596911604:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7296-1)) :=
  base_of_available (lo:=7296) (base:=505596911604) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7296
