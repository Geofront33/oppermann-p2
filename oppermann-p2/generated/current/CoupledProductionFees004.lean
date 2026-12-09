import CoupledFeeTape
import CoupledFeeReceipt
import CoupledFeeBase

namespace OppermannP2.CoupledFee.CoupledProductionFee8448

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8448.bin" 8176
def fee := prices.fee 8176

private def amounts : Array ℕ := #[12776180464633583414086, 12233288275190491452632, 11727757241955569781447, 11248836658784641347735, 10788101814151781600276, 10369746936597367331909, 9980618074257624346520, 9612311691306713666050, 9262572388396324478163, 8929480914435216454717, 8611210457436732762593, 8306263464605159757075, 8012929342431622388436, 7729878388703537778733, 7455723568245866621036, 7189845905635798212535, 6931423844504545828646, 6679334139065400292921, 6432753357863619027839, 6190317740620337888603, 5952598055214557602134, 5720103137134015289545, 5494374523056995410613, 5273033041045319007706, 5053525247335239234652, 4833295114216810815395, 4615429724018441014038, 4398320686212847217999, 4167104270779992816733, 3924795479635391505386, 3662930212887707361575, 3391794432981720009000, 3081210103865781870387, 2683703203077826638708, 2365702162258208783894, 1979450491050249933031, 1640887481940940535398, 1074929148927029700082, 357066605009275765244]

private theorem packets :
    (List.range (packetCount 8176)).all (packetCheck prices 8176 amounts) = true :=
  seedFeeCheck% "row 8448 centered tail packets"

private theorem headPaid : headTotal fee = 200419688329 :=
  seedFeeCheck% "row 8448 head payment"

private theorem tailPaid : tailTotal 8176 amounts = 250138827789470284943472 :=
  seedFeeCheck% "row 8448 aggregate tail payment"

theorem receipt : RowReceipt 8448 8576 507926086108 450558516119 7636818935 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=250138827790) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8448


namespace OppermannP2.CoupledFee.CoupledProductionFee8448
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (507926086108:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8448-1)) :=
  base_of_available (lo:=8448) (base:=507926086108) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8448

namespace OppermannP2.CoupledFee.CoupledProductionFee8576

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8576.bin" 8304
def fee := prices.fee 8304

private def amounts : Array ℕ := #[12639176810510179720116, 12104467694482767327771, 11606658842153791224130, 11141751925307013287638, 10699952286633792847237, 10273428870373907322209, 9885723503333127173965, 9524335876219058416721, 9181587604594060347990, 8855399097871014880660, 8544145444391436507435, 8246146140004659946663, 7960112608619696117193, 7684463665270213216571, 7418026735857453458563, 7159519086826296268539, 6908420390907936239356, 6663981909742687167254, 6425178697846010599600, 6191252017332669169350, 5960929890655314708899, 5734789091686744946066, 5513352317667706114790, 5298130845489568838557, 5086858383058452313027, 4877091073630875429876, 4666380066604159311752, 4457719362864311134464, 4249570708986163495284, 4027580814751392627234, 3794661696300551736284, 3542628758246416305107, 3281426399051538367844, 2981845867329225380021, 2597918198980888367083, 2290728285107345407472, 1917238235051406180225, 1589737178766084174077, 1041678141635200135760, 346095735876683793332]

private theorem packets :
    (List.range (packetCount 8304)).all (packetCheck prices 8304 amounts) = true :=
  seedFeeCheck% "row 8576 centered tail packets"

private theorem headPaid : headTotal fee = 199079240721 :=
  seedFeeCheck% "row 8576 head payment"

private theorem tailPaid : tailTotal 8304 amounts = 252370090260017800006115 :=
  seedFeeCheck% "row 8576 aggregate tail payment"

theorem receipt : RowReceipt 8576 8704 508021277017 451449330982 7598328401 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=252370090261) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8576


namespace OppermannP2.CoupledFee.CoupledProductionFee8576
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (508021277017:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8576-1)) :=
  base_of_available (lo:=8576) (base:=508021277017) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8576

namespace OppermannP2.CoupledFee.CoupledProductionFee8704

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8704.bin" 8432
def fee := prices.fee 8432

private def amounts : Array ℕ := #[12504303759861388324667, 11977512412681158109158, 11487165702284675069091, 11029325322140723236092, 10600629011475341120072, 10191837152980886338087, 9796229951602738830521, 9436023066134491085616, 9099716212546874161254, 8780061573389005133739, 8475274435404508629376, 8183869587023620063721, 7904378912192010669913, 7635626863048601782009, 7376197089401248206680, 7125013331680153860595, 6880915820991472668229, 6643444906702457647392, 6411934426346493350618, 6185431771253902438487, 5963246768415895577302, 5744181178113348779157, 5528821303898196313337, 5317694517859468720507, 5112284937847405463999, 4910427612639745190682, 4709782881146321335023, 4508000045966313304380, 4307984737702698675708, 4108262832793502069159, 3894965807907414067238, 3670906728919180712681, 3428166944410775299672, 3176365166388858868427, 2887215895108890945391, 2516184024707484367603, 2219264269190613800903, 1857914120467153991677, 1540942130644605545551, 1009946498973148330556, 335622849010727594220]

private theorem packets :
    (List.range (packetCount 8432)).all (packetCheck prices 8432 amounts) = true :=
  seedFeeCheck% "row 8704 centered tail packets"

private theorem headPaid : headTotal fee = 197835517075 :=
  seedFeeCheck% "row 8704 head payment"

private theorem tailPaid : tailTotal 8432 amounts = 254473072561253499678490 :=
  seedFeeCheck% "row 8704 aggregate tail payment"

theorem receipt : RowReceipt 8704 8832 508100049444 452308589637 7561139077 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=254473072562) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8704


namespace OppermannP2.CoupledFee.CoupledProductionFee8704
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (508100049444:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8704-1)) :=
  base_of_available (lo:=8704) (base:=508100049444) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8704

namespace OppermannP2.CoupledFee.CoupledProductionFee8832

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8832.bin" 8560
def fee := prices.fee 8560

private def amounts : Array ℕ := #[12371520524684730386270, 11852430810043511002818, 11369304326524139342077, 10918291811561477472025, 10496079915187825753032, 10099521693636195271904, 9720680087247830747742, 9352747239288678923868, 9017418754456747138419, 8703777225766917809374, 8405107905597122342648, 8119774486300302689388, 7846491827197788554942, 7583913316817951040547, 7331009011073584577861, 7086469483873475722318, 6849331448361617360615, 6618520867778304412558, 6393647785152257098061, 6174104837257594032382, 5959014338788925657056, 5747738710010556476891, 5539152752167597800985, 5333843883285397072258, 5132345255623320869849, 4936109961019375278089, 4743069203939894429131, 4550978742726737735275, 4357580863661152677223, 4165695001274071116996, 3973907538721434830182, 3768809410603938029222, 3553119732882454212591, 3319172211722870860078, 3076275570278315259847, 2797023809787897546490, 2438249491619701608495, 2151094281856158302795, 1801302095258514415044, 1494359888910494560673, 979643073211777747395, 325618228860554321471]

private theorem packets :
    (List.range (packetCount 8560)).all (packetCheck prices 8560 amounts) = true :=
  seedFeeCheck% "row 8832 centered tail packets"

private theorem headPaid : headTotal fee = 196684635128 :=
  seedFeeCheck% "row 8832 head payment"

private theorem tailPaid : tailTotal 8560 amounts = 256454247404019192486885 :=
  seedFeeCheck% "row 8832 aggregate tail payment"

theorem receipt : RowReceipt 8832 8960 508165037862 453138882533 7510836535 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=256454247405) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8832


namespace OppermannP2.CoupledFee.CoupledProductionFee8832
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (508165037862:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8832-1)) :=
  base_of_available (lo:=8832) (base:=508165037862) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8832

namespace OppermannP2.CoupledFee.CoupledProductionFee8960

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee8960.bin" 8688
def fee := prices.fee 8688

private def amounts : Array ℕ := #[12240876422636588958925, 11729192033492289018299, 11253089993318510973038, 10808683901764297532674, 10392737677707999620742, 10002156064616243058329, 9634799522946202036770, 9282659777333635674870, 8939836829528707765096, 8626990471182379017972, 8333944934116576837506, 8054352743374209450670, 7786780357377467231061, 7530057367710745110330, 7282987241278703715815, 7044631944272758118377, 6813802771429478655307, 6589614743627359054392, 6371085731312792981843, 6157873682012619390917, 5949432594172255172820, 5744944110169934731125, 5543823211631686131524, 5345006375983452237700, 5149083244816117311318, 4956587463166051720419, 4768942751063276702058, 4584168122083799750733, 4400109593145396283383, 4214595582157444719707, 4030363197389899015733, 3846054755764331511285, 3648698094635298464353, 3440922295379769724991, 3215301424728736441499, 2980848420577868795241, 2710996225345559097691, 2363882517948078181533, 2086018896331951621144, 1747239266754314537489, 1449858650866318197465, 950683393829430035964, 316054387273426004748]

private theorem packets :
    (List.range (packetCount 8688)).all (packetCheck prices 8688 amounts) = true :=
  seedFeeCheck% "row 8960 centered tail packets"

private theorem headPaid : headTotal fee = 195622812937 :=
  seedFeeCheck% "row 8960 head payment"

private theorem tailPaid : tailTotal 8688 amounts = 258319768786253960592856 :=
  seedFeeCheck% "row 8960 aggregate tail payment"

theorem receipt : RowReceipt 8960 9088 508218493469 453942581724 7455588643 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=258319768787) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee8960


namespace OppermannP2.CoupledFee.CoupledProductionFee8960
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (508218493469:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(8960-1)) :=
  base_of_available (lo:=8960) (base:=508218493469) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee8960

namespace OppermannP2.CoupledFee.CoupledProductionFee9088

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee9088.bin" 8816
def fee := prices.fee 8816

private def amounts : Array ℕ := #[12112344723995460079001, 11607850160308858504267, 11138500320851527288068, 10700522605623794236063, 10290638709599053369087, 9905831245864720407902, 9543984999311894767381, 9202631513414525257925, 8874778581513104196578, 8554620125237523709933, 8262214480170950586196, 7987893914959110096919, 7725718703766101253800, 7474376801039782578137, 7232838428626392592008, 7000005893983916259512, 6775045824834144350284, 6556856853571561256645, 6344637673115672101141, 6137476136380645508224, 5935080564879510854448, 5736952138767986279086, 5542331013915482851776, 5350674868603479007855, 5160979525056246248795, 4973832052447374748084, 4789766592700192735635, 4610175714333794052213, 4433161319964248763205, 4256652999746030163769, 4078560607543057129917, 3901541445606873374988, 3724290525823687235595, 3534250834994968842018, 3333965703819387556425, 3116237889285740047012, 2889798294278769328236, 2628880406680038006132, 2292868537769016289304, 2023853514812372607571, 1695574834843584633250, 1407316257738063792019, 922989184980018208219, 306905793069221938629]

private theorem packets :
    (List.range (packetCount 8816)).all (packetCheck prices 8816 amounts) = true :=
  seedFeeCheck% "row 9088 centered tail packets"

private theorem headPaid : headTotal fee = 194646328267 :=
  seedFeeCheck% "row 9088 head payment"

private theorem tailPaid : tailTotal 8816 amounts = 260075408317827883093252 :=
  seedFeeCheck% "row 9088 aggregate tail payment"

theorem receipt : RowReceipt 9088 9216 508262336591 454721736585 7399777205 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=260075408318) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee9088


namespace OppermannP2.CoupledFee.CoupledProductionFee9088
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (508262336591:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(9088-1)) :=
  base_of_available (lo:=9088) (base:=508262336591) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee9088

namespace OppermannP2.CoupledFee.CoupledProductionFee9216

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee9216.bin" 8944
def fee := prices.fee 8944

private def amounts : Array ℕ := #[11985897626854086447388, 11488386779918305173768, 11025593150943153092611, 10593792772772579264575, 10189808771957003917083, 9810587717958594411999, 9454065018007669981179, 9117815035680059999881, 8800132109372162208527, 8494140963652689451840, 8194632045560753728759, 7920812165157797810097, 7663587193348696234143, 7417328928962431347199, 7180869555431348260234, 6953271725177426175991, 6733547182464439863631, 6520936347676794512656, 6314428920836007147580, 6113286833205209609680, 5916668472950577754862, 5724319620572267183040, 5535788098416257589427, 5350362774637382356346, 5167542450671312747896, 4986374782886195191481, 4807444367183433849794, 4631282740224692290040, 4459252372121475501812, 4289531714826830890660, 4120129281133458477036, 3949030967580201642598, 3778817593931045451618, 3608233273305281111517, 3425116320451591645772, 3231927976881477910663, 3021689110596020752919, 2802861249506774934534, 2550442587012120744476, 2225008847243778663449, 1964427138555410628507, 1646168959608851521615, 1366619403899162316601, 896487760326430005390, 298148759461478962313]

private theorem packets :
    (List.range (packetCount 8944)).all (packetCheck prices 8944 amounts) = true :=
  seedFeeCheck% "row 9216 centered tail packets"

private theorem headPaid : headTotal fee = 193751568449 :=
  seedFeeCheck% "row 9216 head payment"

private theorem tailPaid : tailTotal 8944 amounts = 261726597468920718763187 :=
  seedFeeCheck% "row 9216 aggregate tail payment"

theorem receipt : RowReceipt 9216 9344 508298200610 455478165918 7336277772 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=261726597469) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee9216


namespace OppermannP2.CoupledFee.CoupledProductionFee9216
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (508298200610:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(9216-1)) :=
  base_of_available (lo:=9216) (base:=508298200610) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee9216

namespace OppermannP2.CoupledFee.CoupledProductionFee9344

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee9344.bin" 9072
def fee := prices.fee 9072

private def amounts : Array ℕ := #[11861531424331306522140, 11370782036199031261349, 10914357155941163627182, 10488555181085273036831, 10090238886135757793306, 9716455182405237136252, 9365082806815068805223, 9033762595810194168076, 8720811054456137820712, 8424417149796762004949, 8138371542432080246053, 7857629489954162454332, 7600785824058531274764, 7359185148856075134074, 7127521827985778646430, 6904726051593401585946, 6689962330014220622876, 6482322110303680489826, 6281123145805477037226, 6085426249580487069344, 5894556906451609929863, 5707730609649141556073, 5524730251133101135813, 5345141475171939061345, 5168299774485176025410, 4993738713166113226084, 4820554997246801657430, 4649327979108708416320, 4480586241342620081476, 4315661490219042710863, 4152804321006056447948, 3990096898274398534469, 3825597008924523976182, 3661811586934677078505, 3497531011511595141960, 3320970044561465647494, 3134511591290188592005, 2931384483395387537726, 2719792999488625977778, 2475466168647517379773, 2160119283164069814398, 1907581127429257477093, 1598891869536888710846, 1327662847611950689517, 871111599396241451699, 289761248867285332329]

private theorem packets :
    (List.range (packetCount 9072)).all (packetCheck prices 9072 amounts) = true :=
  seedFeeCheck% "row 9344 centered tail packets"

private theorem headPaid : headTotal fee = 192934926765 :=
  seedFeeCheck% "row 9344 head payment"

private theorem tailPaid : tailTotal 9072 amounts = 263278469721574210327290 :=
  seedFeeCheck% "row 9344 aggregate tail payment"

theorem receipt : RowReceipt 9344 9472 508327468387 456213396487 7269420998 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=263278469722) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee9344


namespace OppermannP2.CoupledFee.CoupledProductionFee9344
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (508327468387:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(9344-1)) :=
  base_of_available (lo:=9344) (base:=508327468387) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee9344
