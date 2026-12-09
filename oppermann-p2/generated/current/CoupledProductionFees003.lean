import CoupledFeeTape
import CoupledFeeReceipt
import CoupledFeeBase

namespace OppermannP2.CoupledFee.CoupledProductionFee7424

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7424.bin" 7152
def fee := prices.fee 7152

private def amounts : Array ℕ := #[13911623746398345583808, 13290452887039982055944, 12708625863485481992169, 12161621158205882565185, 11644947136469629663523, 11154933601718380036231, 10688311254441939706683, 10242865659466428691517, 9816470165415997232163, 9406560272103031734024, 9011252018933674236343, 8627921593146713667231, 8256810644988238228358, 7898065150541725884366, 7553338975732908406842, 7218894343909358596040, 6890883080089761011654, 6565512525103125472122, 6246729643218719141757, 5932104701755462019709, 5601438220520158022732, 5258771693728581257501, 4892739755249086459156, 4517098238160436239623, 4091789642247089075340, 3554073830498388790566, 3124631169519834775902, 2607813834481110142874, 2156420918942144782300, 1409399737594212571212, 467234355409522887042]

private theorem packets :
    (List.range (packetCount 7152)).all (packetCheck prices 7152 amounts) = true :=
  seedFeeCheck% "row 7424 centered tail packets"

private theorem headPaid : headTotal fee = 214884172823 :=
  seedFeeCheck% "row 7424 head payment"

private theorem tailPaid : tailTotal 7152 amounts = 226909335818515350929917 :=
  seedFeeCheck% "row 7424 aggregate tail payment"

theorem receipt : RowReceipt 7424 7552 506066670269 441793508642 7528210534 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=226909335819) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7424


namespace OppermannP2.CoupledFee.CoupledProductionFee7424
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (506066670269:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7424-1)) :=
  base_of_available (lo:=7424) (base:=506066670269) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7424

namespace OppermannP2.CoupledFee.CoupledProductionFee7552

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7552.bin" 7280
def fee := prices.fee 7280

private def amounts : Array ℕ := #[13759614838285664681793, 13151155466344897270376, 12581870060444814665139, 12046999376950910662201, 11542700970775330401246, 11064964769681618991315, 10610840971716727710445, 10177192206849817726578, 9762338967021354987194, 9364265800806227398611, 8980813888313275903227, 8610214531737169105879, 8250154866258620407008, 7900902410381107970765, 7562734261468712928712, 7237278198510958994726, 6921054331709636847789, 6610411540126412947029, 6301777133047033471017, 5998968644519705996530, 5699702576649677891285, 5384590024363877644857, 5057527833392998909397, 4707588336436952728619, 4348012303098421262550, 3940223605264008601942, 3423770948967981669279, 3011206460846979447714, 2514056543280823619144, 2079620344251004118985, 1359645684137604471415, 450866872251712009787]

private theorem packets :
    (List.range (packetCount 7280)).all (packetCheck prices 7280 amounts) = true :=
  seedFeeCheck% "row 7552 centered tail packets"

private theorem headPaid : headTotal fee = 212680190882 :=
  seedFeeCheck% "row 7552 head payment"

private theorem tailPaid : tailTotal 7280 amounts = 230413064767892041442554 :=
  seedFeeCheck% "row 7552 aggregate tail payment"

theorem receipt : RowReceipt 7552 7680 506462316896 443093255650 7635720320 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=230413064768) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7552


namespace OppermannP2.CoupledFee.CoupledProductionFee7552
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (506462316896:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7552-1)) :=
  base_of_available (lo:=7552) (base:=506462316896) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7552

namespace OppermannP2.CoupledFee.CoupledProductionFee7680

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7680.bin" 7408
def fee := prices.fee 7408

private def amounts : Array ℕ := #[13607857277659804694444, 13011478809624294824935, 12453849696129598156553, 11930531528989431776428, 11437448272259132227047, 10971208373806312791783, 10528515577253094299936, 10106554900390766205506, 9702746434523111772042, 9315510483338588201299, 8943198950336667376461, 8583786485780911058509, 8235769765641555996825, 7896975983251554247077, 7567790960294481457135, 7248521901562603618557, 6940825769152917456493, 6641409086385945638886, 6346835154151109990324, 6053704778033977269928, 5765730562392177089351, 5480745878818840729896, 5180135195378227648243, 4867646714903880310929, 4532772799095922118587, 4188259376522314787215, 3796935733443000669286, 3300510000476959330619, 2903851034310458317762, 2425267295712939936521, 2006851589411312345897, 1312480344912276109660, 435344886099481416987]

private theorem packets :
    (List.range (packetCount 7408)).all (packetCheck prices 7408 amounts) = true :=
  seedFeeCheck% "row 7680 centered tail packets"

private theorem headPaid : headTotal fee = 210603635757 :=
  seedFeeCheck% "row 7680 head payment"

private theorem tailPaid : tailTotal 7408 amounts = 233721051600043649871121 :=
  seedFeeCheck% "row 7680 aggregate tail payment"

theorem receipt : RowReceipt 7680 7808 506795439028 444324687358 7663271974 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=233721051601) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7680


namespace OppermannP2.CoupledFee.CoupledProductionFee7680
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (506795439028:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7680-1)) :=
  base_of_available (lo:=7680) (base:=506795439028) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7680

namespace OppermannP2.CoupledFee.CoupledProductionFee7808

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7808.bin" 7536
def fee := prices.fee 7536

private def amounts : Array ℕ := #[13456965946793201398234, 12871815833291680096401, 12325259091343667174932, 11812665804514566311736, 11330256134587673761803, 10874418501253122660934, 10442422506123634437577, 10031140585304659395068, 9638280059763802331341, 9261412959550020468414, 8899293244238344083447, 8550388983771247976305, 8212943515721544691481, 7885562389715687542733, 7566289439887823259978, 7255535292439000359084, 6953685295689965187967, 6662371252740524463172, 6378501777744978750586, 6098810517454990719226, 5820076537547291436138, 5545894349820152446407, 5274215604124112287208, 4987142285203320612192, 4688288332372423711188, 4367535105740780583380, 4037164971169129883330, 3661332034495427899585, 3183792879713966512611, 2802138671110684495747, 2341101615582543229670, 1937836925761161755038, 1267727702970624598101, 420610740613989110534]

private theorem packets :
    (List.range (packetCount 7536)).all (packetCheck prices 7536 amounts) = true :=
  seedFeeCheck% "row 7808 centered tail packets"

private theorem headPaid : headTotal fee = 208653146190 :=
  seedFeeCheck% "row 7808 head payment"

private theorem tailPaid : tailTotal 7536 amounts = 236842876888155743631548 :=
  seedFeeCheck% "row 7808 aggregate tail payment"

theorem receipt : RowReceipt 7808 7936 507075674638 445496023079 7672195613 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=236842876889) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7808


namespace OppermannP2.CoupledFee.CoupledProductionFee7808
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (507075674638:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7808-1)) :=
  base_of_available (lo:=7808) (base:=507075674638) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7808

namespace OppermannP2.CoupledFee.CoupledProductionFee7936

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee7936.bin" 7664
def fee := prices.fee 7664

private def amounts : Array ℕ := #[13314560418002170864470, 12732759794743042476932, 12196480798154327925263, 11694069877359068674360, 11221558132462452951986, 10775616206712784276096, 10353284777238275807494, 9951988859125484040007, 9569121005521733392393, 9202535998925577649186, 8850166458036075678932, 8510868529378639686775, 8183350226922354091047, 7865977217559850079588, 7557534671735397552805, 7256189866695724004225, 6962422366508459154077, 6676641561080320917916, 6400480960819803147466, 6131009297745299112196, 5865134035459891767766, 5599784128867367164784, 5338450187127483029032, 5079183945722850085531, 4804769119711316908724, 4518686276008615993537, 4211187796453301175294, 3894112920958249315099, 3532873055079114528652, 3073163591418732858118, 2705680906768865950434, 2261243491405063047122, 1872322687934851449569, 1225225574321983754755, 406612284518027958983]

private theorem packets :
    (List.range (packetCount 7664)).all (packetCheck prices 7664 amounts) = true :=
  seedFeeCheck% "row 7936 centered tail packets"

private theorem headPaid : headTotal fee = 206813259293 :=
  seedFeeCheck% "row 7936 head payment"

private theorem tailPaid : tailTotal 7664 amounts = 239795047026482556470614 :=
  seedFeeCheck% "row 7936 aggregate tail payment"

theorem receipt : RowReceipt 7936 8064 507311086927 446608306320 7700015712 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=239795047027) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee7936


namespace OppermannP2.CoupledFee.CoupledProductionFee7936
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (507311086927:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(7936-1)) :=
  base_of_available (lo:=7936) (base:=507311086927) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee7936

namespace OppermannP2.CoupledFee.CoupledProductionFee8064

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8064.bin" 7792
def fee := prices.fee 7792

private def amounts : Array ℕ := #[13192120675312549566679, 12601533944340977073330, 12068087032504307863435, 11575115661146515993220, 11111996365800707587513, 10675220919620003557486, 10262080074561916602980, 9869793405264339346966, 9496264083394604172539, 9139054955833179274673, 8796357933924141922296, 8466248956237975414955, 8147799372576121335892, 7839822089715854204882, 7540868093124513061704, 7249817122995855777078, 6964993684896181669940, 6686896219345852267528, 6415980292304191644716, 6153852607669933829904, 5897744852241431829876, 5644711203893919858414, 5391828532205744947679, 5142478680260991313321, 4894811154048188381639, 4632247474470148156717, 4358144808386220733905, 4063102543568184886535, 3758542138414332862295, 3411064390597074783223, 2968206060288145593745, 2614121469430959118001, 2185404097672344154034, 1810075895433319232048, 1184825802234147675400, 393301137249488801473]

private theorem packets :
    (List.range (packetCount 7792)).all (packetCheck prices 7792 amounts) = true :=
  seedFeeCheck% "row 8064 centered tail packets"

private theorem headPaid : headTotal fee = 205059940713 :=
  seedFeeCheck% "row 8064 head payment"

private theorem tailPaid : tailTotal 7792 amounts = 242604513730964364496021 :=
  seedFeeCheck% "row 8064 aggregate tail payment"

theorem receipt : RowReceipt 8064 8192 507508469993 447664454444 7691116220 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=242604513731) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8064


namespace OppermannP2.CoupledFee.CoupledProductionFee8064
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (507508469993:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8064-1)) :=
  base_of_available (lo:=8064) (base:=507508469993) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8064

namespace OppermannP2.CoupledFee.CoupledProductionFee8192

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8192.bin" 7920
def fee := prices.fee 7920

private def amounts : Array ℕ := #[13056568521829782642141, 12489035985003129128491, 11946936226611708638595, 11456354986374295956500, 11001932003399508567507, 10573850202022701715085, 10169213694786070387293, 9785490948907071103073, 9420374923341897920017, 9071922289973452347540, 8738037130463559821254, 8417047294194496053233, 8107271381698285455493, 7807871468298396787831, 7517823099516240224160, 7235782479036319992536, 6960755531985784368127, 6691171926019721833267, 6427569359665864511907, 6170420165792321528279, 5921317190280291327366, 5677629229631744608843, 5436554613031880252543, 5195299812081112960975, 4957146832581555807011, 4720331056642880147039, 4468879117560871847894, 4206027843751151520747, 3922706779295030717068, 3629938872505688514355, 3295454799237431310120, 2868538580153982504415, 2527134277896842656608, 2113317977791423094356, 1750882910510382725367, 1146391784569067421546, 380633168636705285313]

private theorem packets :
    (List.range (packetCount 7920)).all (packetCheck prices 7920 amounts) = true :=
  seedFeeCheck% "row 8192 centered tail packets"

private theorem headPaid : headTotal fee = 203406210562 :=
  seedFeeCheck% "row 8192 head payment"

private theorem tailPaid : tailTotal 7920 amounts = 245263614465078651683895 :=
  seedFeeCheck% "row 8192 aggregate tail payment"

theorem receipt : RowReceipt 8192 8320 507673595315 448669825028 7676524479 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=245263614466) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8192


namespace OppermannP2.CoupledFee.CoupledProductionFee8192
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (507673595315:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8192-1)) :=
  base_of_available (lo:=8192) (base:=507673595315) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8192

namespace OppermannP2.CoupledFee.CoupledProductionFee8320

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8320.bin" 8048
def fee := prices.fee 8048

private def amounts : Array ℕ := #[12915314625270277365624, 12363954718110686774005, 11843389531094705236191, 11344307867540915787510, 10891897168649241187595, 10471854484522316402085, 10075279772043584893690, 9699473136094195672097, 9342351610959461193185, 9001777086113832358717, 8676116710837608087144, 8363427117630179281773, 8062262128524604141836, 7771064982667430140933, 7489141246207677314681, 7215555256692416959133, 6949095937445355023514, 6688848176997526336623, 6433359953903825396859, 6183181048713350091597, 5938810177091418943963, 5701811404295758215130, 5469687946254591756777, 5239764665125196641921, 5009373036531079832870, 4781694516377867214619, 4555046711568114888071, 4314025638115266158918, 4061755279439018040887, 3789475974207462394826, 3507833367048528218217, 3185629942009536979319, 2773811473454623363285, 2444419611164415113694, 2044741558534211182998, 1694547082975113945179, 1109798151235296622566, 368567496373261085245]

private theorem packets :
    (List.range (packetCount 8048)).all (packetCheck prices 8048 amounts) = true :=
  seedFeeCheck% "row 8320 centered tail packets"

private theorem headPaid : headTotal fee = 201860730685 :=
  seedFeeCheck% "row 8320 head payment"

private theorem tailPaid : tailTotal 8048 amounts = 247772446591819950243277 :=
  seedFeeCheck% "row 8320 aggregate tail payment"

theorem receipt : RowReceipt 8320 8448 507811394435 449633177277 7668187362 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=247772446592) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8320


namespace OppermannP2.CoupledFee.CoupledProductionFee8320
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (507811394435:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8320-1)) :=
  base_of_available (lo:=8320) (base:=507811394435) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8320
