import OppermannP2.HalfGreavesFamily9600Transfer
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z lowPart joinLow highAcc joinHigh markWord)
open FullExact (PacketMargin packetCount)

namespace R24

abbrev index : Fin 16 := ⟨3, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19861114842 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19861114842 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18493102949 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38354217791 :=
  @joinLow rowCost 1536 0 64 64 19861114842 18493102949 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17143694811 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55497912602 :=
  @joinLow rowCost 1536 0 128 64 38354217791 17143694811 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16170843888 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 71668756490 :=
  @joinLow rowCost 1536 0 192 64 55497912602 16170843888 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14861775589 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86530532079 :=
  @joinLow rowCost 1536 0 256 64 71668756490 14861775589 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13763156911 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100293688990 :=
  @joinLow rowCost 1536 0 320 64 86530532079 13763156911 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13025600297 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 113319289287 :=
  @joinLow rowCost 1536 0 384 64 100293688990 13025600297 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12200783531 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 125520072818 :=
  @joinLow rowCost 1536 0 448 64 113319289287 12200783531 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11528141727 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 137048214545 :=
  @joinLow rowCost 1536 0 512 64 125520072818 11528141727 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10851139090 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 147899353635 :=
  @joinLow rowCost 1536 0 576 64 137048214545 10851139090 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10260648091 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 158160001726 :=
  @joinLow rowCost 1536 0 640 64 147899353635 10260648091 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9743686078 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 167903687804 :=
  @joinLow rowCost 1536 0 704 64 158160001726 9743686078 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9290348303 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 177194036107 :=
  @joinLow rowCost 1536 0 768 64 167903687804 9290348303 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8860541052 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 186054577159 :=
  @joinLow rowCost 1536 0 832 64 177194036107 8860541052 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8463847288 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 194518424447 :=
  @joinLow rowCost 1536 0 896 64 186054577159 8463847288 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8125584453 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 202644008900 :=
  @joinLow rowCost 1536 0 960 64 194518424447 8125584453 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7828628332 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 210472637232 :=
  @joinLow rowCost 1536 0 1024 64 202644008900 7828628332 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7547332253 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 218019969485 :=
  @joinLow rowCost 1536 0 1088 64 210472637232 7547332253 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7304817035 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225324786520 :=
  @joinLow rowCost 1536 0 1152 64 218019969485 7304817035 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7093732708 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232418519228 :=
  @joinLow rowCost 1536 0 1216 64 225324786520 7093732708 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (0, 0) = (115865514664, 1129784252) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 128 (0,0) = (115865514664, 1129784252) :=
  high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (115865514664, 1129784252) = (122987627932, 2733671302) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 256 (0,0) = (122987627932, 2733671302) :=
  @joinHigh rowCost 6912 128 128 (0,0) (115865514664, 1129784252) (122987627932, 2733671302) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (122987627932, 2733671302) = (135091464678, 4474592384) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 384 (0,0) = (135091464678, 4474592384) :=
  @joinHigh rowCost 6784 128 256 (0,0) (122987627932, 2733671302) (135091464678, 4474592384) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (135091464678, 4474592384) = (157800911588, 6463266947) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 512 (0,0) = (157800911588, 6463266947) :=
  @joinHigh rowCost 6656 128 384 (0,0) (135091464678, 4474592384) (157800911588, 6463266947) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (157800911588, 6463266947) = (169295679591, 8753407638) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 640 (0,0) = (169295679591, 8753407638) :=
  @joinHigh rowCost 6528 128 512 (0,0) (157800911588, 6463266947) (169295679591, 8753407638) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (169295679591, 8753407638) = (182788434938, 11202340978) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 768 (0,0) = (182788434938, 11202340978) :=
  @joinHigh rowCost 6400 128 640 (0,0) (169295679591, 8753407638) (182788434938, 11202340978) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (182788434938, 11202340978) = (189340396961, 13798853707) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 896 (0,0) = (189340396961, 13798853707) :=
  @joinHigh rowCost 6272 128 768 (0,0) (182788434938, 11202340978) (189340396961, 13798853707) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (189340396961, 13798853707) = (198366081517, 16571921525) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1024 (0,0) = (198366081517, 16571921525) :=
  @joinHigh rowCost 6144 128 896 (0,0) (189340396961, 13798853707) (198366081517, 16571921525) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (198366081517, 16571921525) = (203546317625, 19466600358) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1152 (0,0) = (203546317625, 19466600358) :=
  @joinHigh rowCost 6016 128 1024 (0,0) (198366081517, 16571921525) (203546317625, 19466600358) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (203546317625, 19466600358) = (208593268277, 22481320929) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1280 (0,0) = (208593268277, 22481320929) :=
  @joinHigh rowCost 5888 128 1152 (0,0) (203546317625, 19466600358) (208593268277, 22481320929) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (208593268277, 22481320929) = (215352462328, 25631899092) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1408 (0,0) = (215352462328, 25631899092) :=
  @joinHigh rowCost 5760 128 1280 (0,0) (208593268277, 22481320929) (215352462328, 25631899092) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (215352462328, 25631899092) = (221301954708, 28925230014) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1536 (0,0) = (221301954708, 28925230014) :=
  @joinHigh rowCost 5632 128 1408 (0,0) (215352462328, 25631899092) (221301954708, 28925230014) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (221301954708, 28925230014) = (226524154562, 32353995637) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1664 (0,0) = (226524154562, 32353995637) :=
  @joinHigh rowCost 5504 128 1536 (0,0) (221301954708, 28925230014) (226524154562, 32353995637) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (226524154562, 32353995637) = (231565730858, 35916810286) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1792 (0,0) = (231565730858, 35916810286) :=
  @joinHigh rowCost 5376 128 1664 (0,0) (226524154562, 32353995637) (231565730858, 35916810286) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (231565730858, 35916810286) = (235825583436, 39605631612) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1920 (0,0) = (235825583436, 39605631612) :=
  @joinHigh rowCost 5248 128 1792 (0,0) (231565730858, 35916810286) (235825583436, 39605631612) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (235825583436, 39605631612) = (239781207996, 43420030952) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2048 (0,0) = (239781207996, 43420030952) :=
  @joinHigh rowCost 5120 128 1920 (0,0) (235825583436, 39605631612) (239781207996, 43420030952) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (239781207996, 43420030952) = (243324483600, 47355619421) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2176 (0,0) = (243324483600, 47355619421) :=
  @joinHigh rowCost 4992 128 2048 (0,0) (239781207996, 43420030952) (243324483600, 47355619421) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (243324483600, 47355619421) = (246552745594, 51411721420) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2304 (0,0) = (246552745594, 51411721420) :=
  @joinHigh rowCost 4864 128 2176 (0,0) (243324483600, 47355619421) (246552745594, 51411721420) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (246552745594, 51411721420) = (249523261251, 55587467500) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2432 (0,0) = (249523261251, 55587467500) :=
  @joinHigh rowCost 4736 128 2304 (0,0) (246552745594, 51411721420) (249523261251, 55587467500) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (249523261251, 55587467500) = (252199429669, 59882208372) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2560 (0,0) = (252199429669, 59882208372) :=
  @joinHigh rowCost 4608 128 2432 (0,0) (249523261251, 55587467500) (252199429669, 59882208372) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (252199429669, 59882208372) = (254672888038, 64295890213) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2688 (0,0) = (254672888038, 64295890213) :=
  @joinHigh rowCost 4480 128 2560 (0,0) (252199429669, 59882208372) (254672888038, 64295890213) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (254672888038, 64295890213) = (256945761171, 68829272518) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2816 (0,0) = (256945761171, 68829272518) :=
  @joinHigh rowCost 4352 128 2688 (0,0) (254672888038, 64295890213) (256945761171, 68829272518) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (256945761171, 68829272518) = (259103319698, 73483957162) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2944 (0,0) = (259103319698, 73483957162) :=
  @joinHigh rowCost 4224 128 2816 (0,0) (256945761171, 68829272518) (259103319698, 73483957162) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (259103319698, 73483957162) = (261134105168, 78262003723) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3072 (0,0) = (261134105168, 78262003723) :=
  @joinHigh rowCost 4096 128 2944 (0,0) (259103319698, 73483957162) (261134105168, 78262003723) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (261134105168, 78262003723) = (263075196006, 83166404566) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3200 (0,0) = (263075196006, 83166404566) :=
  @joinHigh rowCost 3968 128 3072 (0,0) (261134105168, 78262003723) (263075196006, 83166404566) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (263075196006, 83166404566) = (264927581620, 88200114496) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3328 (0,0) = (264927581620, 88200114496) :=
  @joinHigh rowCost 3840 128 3200 (0,0) (263075196006, 83166404566) (264927581620, 88200114496) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (264927581620, 88200114496) = (266697734424, 93366639546) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3456 (0,0) = (266697734424, 93366639546) :=
  @joinHigh rowCost 3712 128 3328 (0,0) (264927581620, 88200114496) (266697734424, 93366639546) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (266697734424, 93366639546) = (268388301618, 98669445025) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3584 (0,0) = (268388301618, 98669445025) :=
  @joinHigh rowCost 3584 128 3456 (0,0) (266697734424, 93366639546) (268388301618, 98669445025) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (268388301618, 98669445025) = (270000909999, 104112591884) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3712 (0,0) = (270000909999, 104112591884) :=
  @joinHigh rowCost 3456 128 3584 (0,0) (268388301618, 98669445025) (270000909999, 104112591884) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (270000909999, 104112591884) = (271542809264, 109700302850) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3840 (0,0) = (271542809264, 109700302850) :=
  @joinHigh rowCost 3328 128 3712 (0,0) (270000909999, 104112591884) (271542809264, 109700302850) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (271542809264, 109700302850) = (273080033352, 115437706439) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3968 (0,0) = (273080033352, 115437706439) :=
  @joinHigh rowCost 3200 128 3840 (0,0) (271542809264, 109700302850) (273080033352, 115437706439) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (273080033352, 115437706439) = (274730452341, 121333109091) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4096 (0,0) = (274730452341, 121333109091) :=
  @joinHigh rowCost 3072 128 3968 (0,0) (273080033352, 115437706439) (274730452341, 121333109091) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (274730452341, 121333109091) = (276351699481, 127393995206) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4224 (0,0) = (276351699481, 127393995206) :=
  @joinHigh rowCost 2944 128 4096 (0,0) (274730452341, 121333109091) (276351699481, 127393995206) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (276351699481, 127393995206) = (277998782350, 133628359671) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4352 (0,0) = (277998782350, 133628359671) :=
  @joinHigh rowCost 2816 128 4224 (0,0) (276351699481, 127393995206) (277998782350, 133628359671) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (277998782350, 133628359671) = (279658234283, 140043939667) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4480 (0,0) = (279658234283, 140043939667) :=
  @joinHigh rowCost 2688 128 4352 (0,0) (277998782350, 133628359671) (279658234283, 140043939667) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (279658234283, 140043939667) = (281276961960, 146648860924) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4608 (0,0) = (281276961960, 146648860924) :=
  @joinHigh rowCost 2560 128 4480 (0,0) (279658234283, 140043939667) (281276961960, 146648860924) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (281276961960, 146648860924) = (282865563488, 153451720933) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4736 (0,0) = (282865563488, 153451720933) :=
  @joinHigh rowCost 2432 128 4608 (0,0) (281276961960, 146648860924) (282865563488, 153451720933) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (282865563488, 153451720933) = (284448818873, 160461708537) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4864 (0,0) = (284448818873, 160461708537) :=
  @joinHigh rowCost 2304 128 4736 (0,0) (282865563488, 153451720933) (284448818873, 160461708537) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (284448818873, 160461708537) = (285987902546, 167688490167) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4992 (0,0) = (285987902546, 167688490167) :=
  @joinHigh rowCost 2176 128 4864 (0,0) (284448818873, 160461708537) (285987902546, 167688490167) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (285987902546, 167688490167) = (287486153077, 175142455748) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 5120 (0,0) = (287486153077, 175142455748) :=
  @joinHigh rowCost 2048 128 4992 (0,0) (285987902546, 167688490167) (287486153077, 175142455748) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (287486153077, 175142455748) = (288972567771, 182834970565) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 5248 (0,0) = (288972567771, 182834970565) :=
  @joinHigh rowCost 1920 128 5120 (0,0) (287486153077, 175142455748) (288972567771, 182834970565) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (288972567771, 182834970565) = (290410086850, 190778089881) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 5376 (0,0) = (290410086850, 190778089881) :=
  @joinHigh rowCost 1792 128 5248 (0,0) (288972567771, 182834970565) (290410086850, 190778089881) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (290410086850, 190778089881) = (291811386871, 198985044156) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 5504 (0,0) = (291811386871, 198985044156) :=
  @joinHigh rowCost 1664 128 5376 (0,0) (290410086850, 190778089881) (291811386871, 198985044156) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (291811386871, 198985044156) = (293199606323, 207470175702) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 5632 (0,0) = (293199606323, 207470175702) :=
  @joinHigh rowCost 1536 128 5504 (0,0) (291811386871, 198985044156) (293199606323, 207470175702) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (293199606323, 207470175702) = (294531926821, 216249020875) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 5760 (0,0) = (294531926821, 216249020875) :=
  @joinHigh rowCost 1408 128 5632 (0,0) (293199606323, 207470175702) (294531926821, 216249020875) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (294531926821, 216249020875) = (295840412364, 225338818385) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 5888 (0,0) = (295840412364, 225338818385) :=
  @joinHigh rowCost 1280 128 5760 (0,0) (294531926821, 216249020875) (295840412364, 225338818385) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (295840412364, 225338818385) = (297133303500, 234758261397) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6016 (0,0) = (297133303500, 234758261397) :=
  @joinHigh rowCost 1152 128 5888 (0,0) (295840412364, 225338818385) (297133303500, 234758261397) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (297133303500, 234758261397) = (298365452148, 244527790185) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6144 (0,0) = (298365452148, 244527790185) :=
  @joinHigh rowCost 1024 128 6016 (0,0) (297133303500, 234758261397) (298365452148, 244527790185) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (298365452148, 244527790185) = (299585943889, 254670356541) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6272 (0,0) = (299585943889, 254670356541) :=
  @joinHigh rowCost 896 128 6144 (0,0) (298365452148, 244527790185) (299585943889, 254670356541) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (299585943889, 254670356541) = (300777335845, 265210948351) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6400 (0,0) = (300777335845, 265210948351) :=
  @joinHigh rowCost 768 128 6272 (0,0) (299585943889, 254670356541) (300777335845, 265210948351) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (300777335845, 265210948351) = (301928016889, 276177453539) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6528 (0,0) = (301928016889, 276177453539) :=
  @joinHigh rowCost 640 128 6400 (0,0) (300777335845, 265210948351) (301928016889, 276177453539) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (301928016889, 276177453539) = (303067561044, 287601086897) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6656 (0,0) = (303067561044, 287601086897) :=
  @joinHigh rowCost 512 128 6528 (0,0) (301928016889, 276177453539) (303067561044, 287601086897) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (303067561044, 287601086897) = (304164787279, 299516489693) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6784 (0,0) = (304164787279, 299516489693) :=
  @joinHigh rowCost 384 128 6656 (0,0) (303067561044, 287601086897) (304164787279, 299516489693) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (304164787279, 299516489693) = (305240492023, 311962871966) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6912 (0,0) = (305240492023, 311962871966) :=
  @joinHigh rowCost 256 128 6784 (0,0) (304164787279, 299516489693) (305240492023, 311962871966) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (305240492023, 311962871966) = (306300441871, 324984300529) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7040 (0,0) = (306300441871, 324984300529) :=
  @joinHigh rowCost 128 128 6912 (0,0) (305240492023, 311962871966) (306300441871, 324984300529) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (306300441871, 324984300529) = (307527418267, 338635760883) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7168 (0,0) = (307527418267, 338635760883) :=
  @joinHigh rowCost 0 128 7040 (0,0) (306300441871, 324984300529) (307527418267, 338635760883) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592463391291 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 571089446561 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 138587999 := by decide +kernel

theorem net_word : ((592463391291*(Y row-256)/Y row:ℕ):ℤ) - 571089446561 -
    squareWords row.lo row.hi row.bits Grid.Q = 6043987723 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 264) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^78-1 ≤ n) (upper : n ≤ 2^79-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=78) (upper:=79)
    (by omega : 2^78 ≤ n+1) (by omega : n+1 ≤ 2^79)
  have fit : packetCount (profile4096.row index) ≤ 264 := by decide
  exact @row_from_prefix theta root index 264 checked fit positive n score

end R24

end OppermannP2.HalfGreaves.CachedProfile.Family9600
