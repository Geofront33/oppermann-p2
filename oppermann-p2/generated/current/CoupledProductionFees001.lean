import CoupledFeeTape
import CoupledFeeReceipt
import CoupledFeeBase

namespace OppermannP2.CoupledFee.CoupledProductionFee5504

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5504.bin" 5168
def fee := prices.fee 5168

private def amounts : Array ℕ := #[15352977342630902300974, 14416747829113288090419, 13518956521544446422818, 12663361961774308879820, 11841113738527659320586, 11008258314487981190766, 10171640725393293521789, 9306525425214861632360, 8437617593997307289524, 7488882708299752207618, 6346692346016813783068, 5404339308021906255447, 4304643271320461549002, 3269653645214778576427, 1711983550293294299255, 155401639729530829165]

private theorem packets :
    (List.range (packetCount 5168)).all (packetCheck prices 5168 amounts) = true :=
  seedFeeCheck% "row 5504 centered tail packets"

private theorem headPaid : headTotal fee = 254631134912 :=
  seedFeeCheck% "row 5504 head payment"

private theorem tailPaid : tailTotal 5168 amounts = 135398795921580586149038 :=
  seedFeeCheck% "row 5504 aggregate tail payment"

theorem receipt : RowReceipt 5504 5568 476617094541 390029930834 10966442500 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=135398795922) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5504


namespace OppermannP2.CoupledFee.CoupledProductionFee5504
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (476617094541:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5504-1)) :=
  base_of_available (lo:=5504) (base:=476617094541) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5504

namespace OppermannP2.CoupledFee.CoupledProductionFee5568

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5568.bin" 5232
def fee := prices.fee 5232

private def amounts : Array ℕ := #[15338078647761140827982, 14420921605976224549808, 13540271402267638047210, 12698626009677168273733, 11897338461139577643776, 11099283492473022542592, 10302428360316433913873, 9472315702231853250134, 8618176469412916316991, 7803031670823403998686, 6711954716445707211909, 5723763316161569760479, 4764776927937533713756, 3671182138907913017873, 2521722177451713655130, 760858214680070441095]

private theorem packets :
    (List.range (packetCount 5232)).all (packetCheck prices 5232 amounts) = true :=
  seedFeeCheck% "row 5568 centered tail packets"

private theorem headPaid : headTotal fee = 253317944809 :=
  seedFeeCheck% "row 5568 head payment"

private theorem tailPaid : tailTotal 5232 amounts = 139344729313663887165027 :=
  seedFeeCheck% "row 5568 aggregate tail payment"

theorem receipt : RowReceipt 5568 5632 478972445762 392662674123 11227660186 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=139344729314) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5568


namespace OppermannP2.CoupledFee.CoupledProductionFee5568
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (478972445762:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5568-1)) :=
  base_of_available (lo:=5568) (base:=478972445762) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5568

namespace OppermannP2.CoupledFee.CoupledProductionFee5632

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5632.bin" 5360
def fee := prices.fee 5360

private def amounts : Array ℕ := #[15613890845772904680289, 14722903969892814242536, 13877262085400049068218, 13065484997496742306351, 12292285436524156683910, 11549813809662749488152, 10797130614890706764977, 10040605583674854091879, 9257828062234626177130, 8473891204378770714203, 7614018779310559458027, 6561995672483664002551, 5726523649548824170418, 4745787734227572404700, 3897770758476414772058, 2531669955787233244411, 834822289768531159852]

private theorem packets :
    (List.range (packetCount 5360)).all (packetCheck prices 5360 amounts) = true :=
  seedFeeCheck% "row 5632 centered tail packets"

private theorem headPaid : headTotal fee = 254611456011 :=
  seedFeeCheck% "row 5632 head payment"

private theorem tailPaid : tailTotal 5360 amounts = 151603685449531173429662 :=
  seedFeeCheck% "row 5632 aggregate tail payment"

theorem receipt : RowReceipt 5632 5760 481184022265 406215141461 1298405761 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=151603685450) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5632


namespace OppermannP2.CoupledFee.CoupledProductionFee5632
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (481184022265:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5632-1)) :=
  base_of_available (lo:=5632) (base:=481184022265) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5632

namespace OppermannP2.CoupledFee.CoupledProductionFee5760

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5760.bin" 5488
def fee := prices.fee 5488

private def amounts : Array ℕ := #[15541911091025739227549, 14674096987585943126004, 13856485207866520583322, 13077897789230459350996, 12328096684999156762724, 11611645646922612974090, 10922247159957572018443, 10220601759449438949736, 9513624936012290432408, 8779638017181706370641, 8043060725662173515685, 7232508738732501210099, 6237984792787783260993, 5447583739119389976678, 4517693254777362235664, 3712789264325498862137, 2412961823521437278099, 796044131945049950797]

private theorem packets :
    (List.range (packetCount 5488)).all (packetCheck prices 5488 amounts) = true :=
  seedFeeCheck% "row 5760 centered tail packets"

private theorem headPaid : headTotal fee = 251679272007 :=
  seedFeeCheck% "row 5760 head payment"

private theorem tailPaid : tailTotal 5488 amounts = 158926871751102636086065 :=
  seedFeeCheck% "row 5760 aggregate tail payment"

theorem receipt : RowReceipt 5760 5888 485201180541 410606143759 2007144879 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=158926871752) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5760


namespace OppermannP2.CoupledFee.CoupledProductionFee5760
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (485201180541:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5760-1)) :=
  base_of_available (lo:=5760) (base:=485201180541) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5760

namespace OppermannP2.CoupledFee.CoupledProductionFee5888

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee5888.bin" 5616
def fee := prices.fee 5616

private def amounts : Array ℕ := #[15465013935310416303555, 14614400880771391259434, 13818068282633475924548, 13065428743179145559014, 12346525158758833659176, 11651825071240923303313, 10986698135078143339708, 10344689089092986768776, 9689451610191414406425, 9027152059800996144466, 8337796812392568392239, 7644297221646083831933, 6879128078580340880110, 5937379243678461514411, 5188603680661279604306, 4305629192263343058039, 3540700673278347762090, 2302377223534747277632, 759939700301757319714]

private theorem packets :
    (List.range (packetCount 5616)).all (packetCheck prices 5616 amounts) = true :=
  seedFeeCheck% "row 5888 centered tail packets"

private theorem headPaid : headTotal fee = 248695287711 :=
  seedFeeCheck% "row 5888 head payment"

private theorem tailPaid : tailTotal 5616 amounts = 165905104792394656308889 :=
  seedFeeCheck% "row 5888 aggregate tail payment"

theorem receipt : RowReceipt 5888 6016 488717421362 414600392504 2633727340 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=165905104793) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee5888


namespace OppermannP2.CoupledFee.CoupledProductionFee5888
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (488717421362:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(5888-1)) :=
  base_of_available (lo:=5888) (base:=488717421362) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee5888

namespace OppermannP2.CoupledFee.CoupledProductionFee6016

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6016.bin" 5744
def fee := prices.fee 5744

private def amounts : Array ℕ := #[15378555083449905887319, 14549652083223335784878, 13769008212384389709908, 13035978470299838210127, 12341164728832965986744, 11675326492382108193306, 11030445944896711351430, 10411165045130838955264, 9812189998563285003349, 9198796874673393418962, 8577313795915546220212, 7928542309279629338497, 7274600220983348589155, 6551018113904855901673, 5658059575705109407258, 4947651256099350529494, 4108192786453744219638, 3380292808014756604803, 2199255509488107032465, 726218076191382592191]

private theorem packets :
    (List.range (packetCount 5744)).all (packetCheck prices 5744 amounts) = true :=
  seedFeeCheck% "row 6016 centered tail packets"

private theorem headPaid : headTotal fee = 245671215832 :=
  seedFeeCheck% "row 6016 head payment"

private theorem tailPaid : tailTotal 5744 amounts = 172553427385872602936673 :=
  seedFeeCheck% "row 6016 aggregate tail payment"

theorem receipt : RowReceipt 6016 6144 491776099671 418224643218 4111438643 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=172553427386) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6016


namespace OppermannP2.CoupledFee.CoupledProductionFee6016
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (491776099671:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6016-1)) :=
  base_of_available (lo:=6016) (base:=491776099671) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6016

namespace OppermannP2.CoupledFee.CoupledProductionFee6144

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6144.bin" 5872
def fee := prices.fee 5872

private def amounts : Array ℕ := #[15281086636759336984342, 14475500131162555926195, 13714816355448434127477, 12996150239574630425301, 12319464554401887813002, 11676078799141059401680, 11058185981461636226895, 10457821269169890602459, 9880152878619640805614, 9319961748644063515314, 8744753980668131391384, 8160366204374225370113, 7548845947553425215611, 6931122484824608824601, 6245928281054224211144, 5397998073064123411785, 4723138713035507873817, 3924020762269235747408, 3230559926390241817829, 2102893044675006024117, 694708945093218702719]

private theorem packets :
    (List.range (packetCount 5872)).all (packetCheck prices 5872 amounts) = true :=
  seedFeeCheck% "row 6144 centered tail packets"

private theorem headPaid : headTotal fee = 242620933756 :=
  seedFeeCheck% "row 6144 head payment"

private theorem tailPaid : tailTotal 5872 amounts = 178883554957385084418807 :=
  seedFeeCheck% "row 6144 aggregate tail payment"

theorem receipt : RowReceipt 6144 6272 494417498124 421504488714 4603401097 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=178883554958) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6144


namespace OppermannP2.CoupledFee.CoupledProductionFee6144
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (494417498124:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6144-1)) :=
  base_of_available (lo:=6144) (base:=494417498124) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6144

namespace OppermannP2.CoupledFee.CoupledProductionFee6272

open HalfTerminalQuadratic
open HalfTerminalQuadratic.SharpPacket (Prices)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def prices : Prices := coupledFeeTape% "CoupledProductionFee6272.bin" 6000
def fee := prices.fee 6000

private def amounts : Array ℕ := #[15171289951517130826579, 14390594754684048386290, 13651406843699062244849, 12951155572919978007783, 12287664232436272491898, 11661100268060977189435, 11064157015249338113051, 10489115570297603923724, 9929148340131486356199, 9388990480574848977018, 8864152691835051035616, 8323640171180171403911, 7773264592126213886360, 7195839774665479506959, 6611493482376829889086, 5961672375018582375417, 5155504881362815118293, 4513566897339573655629, 3751982732385464127947, 3090554537569035062936, 2012743922006182999106, 665197430852353380742]

private theorem packets :
    (List.range (packetCount 6000)).all (packetCheck prices 6000 amounts) = true :=
  seedFeeCheck% "row 6272 centered tail packets"

private theorem headPaid : headTotal fee = 239559313775 :=
  seedFeeCheck% "row 6272 head payment"

private theorem tailPaid : tailTotal 6000 amounts = 184904236518288498958828 :=
  seedFeeCheck% "row 6272 aggregate tail payment"

theorem receipt : RowReceipt 6272 6400 496677496921 424463550294 5037370292 fee := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact mass_of_packets (tail:=184904236519) prices amounts (by decide) (by decide)
    (fun i inside => List.all_eq_true.mp packets i (List.mem_range.mpr inside))
    (tailPaid.trans_le (by decide)) headPaid (by decide)

#print axioms receipt

end OppermannP2.CoupledFee.CoupledProductionFee6272


namespace OppermannP2.CoupledFee.CoupledProductionFee6272
open HalfTerminalQuadratic.Shared

theorem baseRead :
    (496677496921:ℤ) ≤ -(HardColumns.table PromotedCutoff.checkpoint).neg (33536-(6272-1)) :=
  base_of_available (lo:=6272) (base:=496677496921) (by decide +kernel)

#print axioms baseRead
end OppermannP2.CoupledFee.CoupledProductionFee6272
