import CoupledFeeTape
import CoupledFeeReceipt
import CoupledFeeBase

namespace OppermannP2.CoupledFee.CoupledProductionFee4992

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee4992.bin" 4656
def fee := prices.fee 4656

private def amounts : Array ℕ := #[15205541093460644484461, 14064102086576825737169, 12933367666256499425986, 11780973274673326561285, 10636549133535331620542, 9403782468520453891943, 7940150270198559551653, 6737655665078119816618, 5349386541210197774033, 4050563267484090316862, 2115329393292194498405, 191678217410109182842]

private theorem packets :
    (List.range (packetCount 4656)).all (packetCheck prices 4656 amounts) = true :=
  seedFeeCheck% "row 4992 centered tail packets"

private theorem headPaid : headTotal fee = 264002452421 :=
  seedFeeCheck% "row 4992 head payment"

private theorem tailPaid : tailTotal 4656 amounts = 100409079077696352861799 :=
  seedFeeCheck% "row 4992 aggregate tail payment"

theorem receipt : RowReceipt 4992 5056 451723237110 364411531499 2553247608 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=100409079078) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee4992


namespace OppermannP2.CoupledFee.CoupledProductionFee4992
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (451723237110:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(4992-1)) :=
  base_of_available (lo:=4992) (base:=451723237110) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee4992

namespace OppermannP2.CoupledFee.CoupledProductionFee5056

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5056.bin" 4720
def fee := prices.fee 4720

private def amounts : Array ℕ := #[15257205229151865577947, 14161322769476140165459, 13081962631407501624818, 11974631023183195007181, 10849621768965990594118, 9784697470901962768750, 8386004724581566350624, 7126176055856071632280, 5913031207039924240951, 4541735811315639388757, 3111061435869610484729, 936520278391923429020]

private theorem packets :
    (List.range (packetCount 4720)).all (packetCheck prices 4720 amounts) = true :=
  seedFeeCheck% "row 5056 centered tail packets"

private theorem headPaid : headTotal fee = 262972368129 :=
  seedFeeCheck% "row 5056 head payment"

private theorem tailPaid : tailTotal 4720 amounts = 105123970406141391264634 :=
  seedFeeCheck% "row 5056 aggregate tail payment"

theorem receipt : RowReceipt 5056 5120 455500826532 368096338536 6605560875 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=105123970407) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5056


namespace OppermannP2.CoupledFee.CoupledProductionFee5056
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (455500826532:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5056-1)) :=
  base_of_available (lo:=5056) (base:=455500826532) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5056

namespace OppermannP2.CoupledFee.CoupledProductionFee5120

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5120.bin" 4784
def fee := prices.fee 4784

private def amounts : Array ℕ := #[15289713325238701714162, 14240089952412368649833, 13189919226778721456245, 12145500401343441745322, 11077010335474393480806, 10011960208053181829617, 8861536988667382631922, 7489461959998917101257, 6361560449310579978725, 5054965037195018605357, 3831060777436302531276, 2001917786187532805597, 181532335117542598889]

private theorem packets :
    (List.range (packetCount 4784)).all (packetCheck prices 4784 amounts) = true :=
  seedFeeCheck% "row 5120 centered tail packets"

private theorem headPaid : headTotal fee = 261898055278 :=
  seedFeeCheck% "row 5120 head payment"

private theorem tailPaid : tailTotal 4784 amounts = 109736228783214085129008 :=
  seedFeeCheck% "row 5120 aggregate tail payment"

theorem receipt : RowReceipt 5120 5184 459069725445 371634284062 7063172768 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=109736228784) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5120


namespace OppermannP2.CoupledFee.CoupledProductionFee5120
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (459069725445:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5120-1)) :=
  base_of_available (lo:=5120) (base:=459069725445) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5120

namespace OppermannP2.CoupledFee.CoupledProductionFee5184

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5184.bin" 4848
def fee := prices.fee 4848

private def amounts : Array ℕ := #[15317252281553942459817, 14293662803687023338645, 13285918433089929688940, 12289515882758550962010, 11263184937033610257310, 10216203398308916931536, 9223849111911826566259, 7912791986068498081474, 6730847220444711091400, 5589708190131334649488, 4297196419354225749056, 2945587613414365846466, 887363734645727059981]

private theorem packets :
    (List.range (packetCount 4848)).all (packetCheck prices 4848 amounts) = true :=
  seedFeeCheck% "row 5184 centered tail packets"

private theorem headPaid : headTotal fee = 260776712072 :=
  seedFeeCheck% "row 5184 head payment"

private theorem tailPaid : tailTotal 4848 amounts = 114253082012402662682382 :=
  seedFeeCheck% "row 5184 aggregate tail payment"

theorem receipt : RowReceipt 5184 5248 462439642529 375029794085 7485808711 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=114253082013) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5184


namespace OppermannP2.CoupledFee.CoupledProductionFee5184
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (462439642529:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5184-1)) :=
  base_of_available (lo:=5184) (base:=462439642529) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5184

namespace OppermannP2.CoupledFee.CoupledProductionFee5248

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5248.bin" 4912
def fee := prices.fee 4912

private def amounts : Array ℕ := #[15339433165989673613780, 14329181339612406389798, 13364540809076034014265, 12395314817750319378078, 11427937756867320590805, 10434072035114831951413, 9441430162867653028887, 8364504854511997773947, 7076478388786849387673, 6015896661578622801039, 4784469425778703922502, 3628779716860822469692, 1897643210141774847522, 172106139463285579764]

private theorem packets :
    (List.range (packetCount 4912)).all (packetCheck prices 4912 amounts) = true :=
  seedFeeCheck% "row 5248 centered tail packets"

private theorem headPaid : headTotal fee = 259616119672 :=
  seedFeeCheck% "row 5248 head payment"

private theorem tailPaid : tailTotal 4912 amounts = 118671788484400295749165 :=
  seedFeeCheck% "row 5248 aggregate tail payment"

theorem receipt : RowReceipt 5248 5312 465620231769 378287908157 7875667684 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=118671788485) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5248


namespace OppermannP2.CoupledFee.CoupledProductionFee5248
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (465620231769:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5248-1)) :=
  base_of_available (lo:=5248) (base:=465620231769) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5248

namespace OppermannP2.CoupledFee.CoupledProductionFee5312

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5312.bin" 4976
def fee := prices.fee 4976

private def amounts : Array ℕ := #[15353829359509133985516, 14359929764371434016964, 13419438999254460192598, 12489829824970909124034, 11567427508984370526090, 10613145033645731594332, 9637345594132844748453, 8709689148149126125855, 7479031666096611201852, 6367361552435507046233, 5292439770123120813384, 4071758062887231511133, 2793187951989074369251, 841839601350583243186]

private theorem packets :
    (List.range (packetCount 4976)).all (packetCheck prices 4976 amounts) = true :=
  seedFeeCheck% "row 5312 centered tail packets"

private theorem headPaid : headTotal fee = 258416689931 :=
  seedFeeCheck% "row 5312 head payment"

private theorem tailPaid : tailTotal 4976 amounts = 122996253837900138498881 :=
  seedFeeCheck% "row 5312 aggregate tail payment"

theorem receipt : RowReceipt 5312 5376 468620363239 381412943769 10037366155 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=122996253838) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5312


namespace OppermannP2.CoupledFee.CoupledProductionFee5312
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (468620363239:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5312-1)) :=
  base_of_available (lo:=5312) (base:=468620363239) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5312

namespace OppermannP2.CoupledFee.CoupledProductionFee5376

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5376.bin" 5040
def fee := prices.fee 5040

private def amounts : Array ℕ := #[15362783446809239368663, 14385548575244106154798, 13457297352144912629256, 12567959226424472264643, 11670920918484129416665, 10772018015948282995180, 9846171615253759974424, 8918188681416908456741, 7908638219772702831669, 6696584220506615932414, 5697882796114963746472, 4534977115784116889653, 3442242563617553348387, 1801161297598370133893, 163451804578189450049]

private theorem packets :
    (List.range (packetCount 5040)).all (packetCheck prices 5040 amounts) = true :=
  seedFeeCheck% "row 5376 centered tail packets"

private theorem headPaid : headTotal fee = 257183177314 :=
  seedFeeCheck% "row 5376 head payment"

private theorem tailPaid : tailTotal 5040 amounts = 127225825849698323592907 :=
  seedFeeCheck% "row 5376 aggregate tail payment"

theorem receipt : RowReceipt 5376 5440 471448244175 384409003164 8566372031 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=127225825850) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5376


namespace OppermannP2.CoupledFee.CoupledProductionFee5376
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (471448244175:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5376-1)) :=
  base_of_available (lo:=5376) (base:=471448244175) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5376

namespace OppermannP2.CoupledFee.CoupledProductionFee5440

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5440.bin" 5104
def fee := prices.fee 5104

private def amounts : Array ℕ := #[15362456939238621475030, 14403754797801074473015, 13490581153348352039172, 12623713259656748179810, 11763755533761214930339, 10907131266661904389519, 10018431563922650143589, 9106206779630505501673, 8237719905450624846143, 7079791009066467007832, 6032749672510292345218, 5018153238921855906160, 3863729741715296239289, 2652194543299581375024, 799851202559306246767]

private theorem packets :
    (List.range (packetCount 5104)).all (packetCheck prices 5104 amounts) = true :=
  seedFeeCheck% "row 5440 centered tail packets"

private theorem headPaid : headTotal fee = 255919873560 :=
  seedFeeCheck% "row 5440 head payment"

private theorem tailPaid : tailTotal 5104 amounts = 131360220607544495098580 :=
  seedFeeCheck% "row 5440 aggregate tail payment"

theorem receipt : RowReceipt 5440 5504 474111519190 387280094168 10682132710 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=131360220608) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5440


namespace OppermannP2.CoupledFee.CoupledProductionFee5440
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (474111519190:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5440-1)) :=
  base_of_available (lo:=5440) (base:=474111519190) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5440
