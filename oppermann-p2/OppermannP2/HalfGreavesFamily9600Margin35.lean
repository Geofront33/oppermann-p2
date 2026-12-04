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

namespace R35

abbrev index : Fin 16 := ⟨14, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20306292322 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20306292322 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18908352011 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39214644333 :=
  @joinLow rowCost 1536 0 64 64 20306292322 18908352011 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17527629086 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56742273419 :=
  @joinLow rowCost 1536 0 128 64 39214644333 17527629086 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16529569889 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73271843308 :=
  @joinLow rowCost 1536 0 192 64 56742273419 16529569889 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15184961597 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88456804905 :=
  @joinLow rowCost 1536 0 256 64 73271843308 15184961597 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14052512409 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102509317314 :=
  @joinLow rowCost 1536 0 320 64 88456804905 14052512409 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13285323537 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115794640851 :=
  @joinLow rowCost 1536 0 384 64 102509317314 13285323537 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12425351863 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128219992714 :=
  @joinLow rowCost 1536 0 448 64 115794640851 12425351863 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11717031660 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139937024374 :=
  @joinLow rowCost 1536 0 512 64 128219992714 11717031660 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11001262916 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150938287290 :=
  @joinLow rowCost 1536 0 576 64 139937024374 11001262916 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10370795896 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161309083186 :=
  @joinLow rowCost 1536 0 640 64 150938287290 10370795896 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9812447997 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 171121531183 :=
  @joinLow rowCost 1536 0 704 64 161309083186 9812447997 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9316044091 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 180437575274 :=
  @joinLow rowCost 1536 0 768 64 171121531183 9316044091 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8841350820 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 189278926094 :=
  @joinLow rowCost 1536 0 832 64 180437575274 8841350820 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8398255042 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 197677181136 :=
  @joinLow rowCost 1536 0 896 64 189278926094 8398255042 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8011810540 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 205688991676 :=
  @joinLow rowCost 1536 0 960 64 197677181136 8011810540 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7664630833 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 213353622509 :=
  @joinLow rowCost 1536 0 1024 64 205688991676 7664630833 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7331487531 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 220685110040 :=
  @joinLow rowCost 1536 0 1088 64 213353622509 7331487531 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7034915787 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 227720025827 :=
  @joinLow rowCost 1536 0 1152 64 220685110040 7034915787 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6767378553 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 234487404380 :=
  @joinLow rowCost 1536 0 1216 64 227720025827 6767378553 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (0, 0) = (101545057795, 866960029) := by decide +kernel

theorem throughHigh8448 : highAcc rowCost 8448 128 (0,0) = (101545057795, 866960029) :=
  high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (101545057795, 866960029) = (107786909873, 2095889242) := by decide +kernel

theorem throughHigh8320 : highAcc rowCost 8320 256 (0,0) = (107786909873, 2095889242) :=
  @joinHigh rowCost 8320 128 128 (0,0) (101545057795, 866960029) (107786909873, 2095889242) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (107786909873, 2095889242) = (118394766796, 3427587146) := by decide +kernel

theorem throughHigh8192 : highAcc rowCost 8192 384 (0,0) = (118394766796, 3427587146) :=
  @joinHigh rowCost 8192 128 256 (0,0) (107786909873, 2095889242) (118394766796, 3427587146) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (118394766796, 3427587146) = (138297428133, 4946189923) := by decide +kernel

theorem throughHigh8064 : highAcc rowCost 8064 512 (0,0) = (138297428133, 4946189923) :=
  @joinHigh rowCost 8064 128 384 (0,0) (118394766796, 3427587146) (138297428133, 4946189923) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (138297428133, 4946189923) = (148371494473, 6691976193) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 640 (0,0) = (148371494473, 6691976193) :=
  @joinHigh rowCost 7936 128 512 (0,0) (138297428133, 4946189923) (148371494473, 6691976193) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (148371494473, 6691976193) = (160196605901, 8555448407) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 768 (0,0) = (160196605901, 8555448407) :=
  @joinHigh rowCost 7808 128 640 (0,0) (148371494473, 6691976193) (160196605901, 8555448407) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (160196605901, 8555448407) = (165938774865, 10527595153) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 896 (0,0) = (165938774865, 10527595153) :=
  @joinHigh rowCost 7680 128 768 (0,0) (160196605901, 8555448407) (165938774865, 10527595153) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (165938774865, 10527595153) = (173848925375, 12629869172) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 1024 (0,0) = (173848925375, 12629869172) :=
  @joinHigh rowCost 7552 128 896 (0,0) (165938774865, 10527595153) (173848925375, 12629869172) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (173848925375, 12629869172) = (178388907581, 14820082362) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 1152 (0,0) = (178388907581, 14820082362) :=
  @joinHigh rowCost 7424 128 1024 (0,0) (173848925375, 12629869172) (178388907581, 14820082362) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (178388907581, 14820082362) = (182812077815, 17096584642) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 1280 (0,0) = (182812077815, 17096584642) :=
  @joinHigh rowCost 7296 128 1152 (0,0) (178388907581, 14820082362) (182812077815, 17096584642) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (182812077815, 17096584642) = (188735865860, 19470804495) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 1408 (0,0) = (188735865860, 19470804495) :=
  @joinHigh rowCost 7168 128 1280 (0,0) (182812077815, 17096584642) (188735865860, 19470804495) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (188735865860, 19470804495) = (193950027722, 21947382690) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1536 (0,0) = (193950027722, 21947382690) :=
  @joinHigh rowCost 7040 128 1408 (0,0) (188735865860, 19470804495) (193950027722, 21947382690) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (193950027722, 21947382690) = (198526787144, 24520233287) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1664 (0,0) = (198526787144, 24520233287) :=
  @joinHigh rowCost 6912 128 1536 (0,0) (193950027722, 21947382690) (198526787144, 24520233287) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (198526787144, 24520233287) = (202945247269, 27187723206) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1792 (0,0) = (202945247269, 27187723206) :=
  @joinHigh rowCost 6784 128 1664 (0,0) (198526787144, 24520233287) (202945247269, 27187723206) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (202945247269, 27187723206) = (206678601214, 29943232146) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1920 (0,0) = (206678601214, 29943232146) :=
  @joinHigh rowCost 6656 128 1792 (0,0) (202945247269, 27187723206) (206678601214, 29943232146) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (206678601214, 29943232146) = (210145328356, 32785830542) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 2048 (0,0) = (210145328356, 32785830542) :=
  @joinHigh rowCost 6528 128 1920 (0,0) (206678601214, 29943232146) (210145328356, 32785830542) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (210145328356, 32785830542) = (213250671020, 35711621556) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 2176 (0,0) = (213250671020, 35711621556) :=
  @joinHigh rowCost 6400 128 2048 (0,0) (210145328356, 32785830542) (213250671020, 35711621556) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (213250671020, 35711621556) = (216079934341, 38719460361) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 2304 (0,0) = (216079934341, 38719460361) :=
  @joinHigh rowCost 6272 128 2176 (0,0) (213250671020, 35711621556) (216079934341, 38719460361) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (216079934341, 38719460361) = (218683307613, 41808034847) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 2432 (0,0) = (218683307613, 41808034847) :=
  @joinHigh rowCost 6144 128 2304 (0,0) (216079934341, 38719460361) (218683307613, 41808034847) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (218683307613, 41808034847) = (221028713643, 44976172110) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2560 (0,0) = (221028713643, 44976172110) :=
  @joinHigh rowCost 6016 128 2432 (0,0) (218683307613, 41808034847) (221028713643, 44976172110) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (221028713643, 44976172110) = (223196463674, 48223110182) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2688 (0,0) = (223196463674, 48223110182) :=
  @joinHigh rowCost 5888 128 2560 (0,0) (221028713643, 44976172110) (223196463674, 48223110182) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (223196463674, 48223110182) = (225188419902, 51548652442) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2816 (0,0) = (225188419902, 51548652442) :=
  @joinHigh rowCost 5760 128 2688 (0,0) (223196463674, 48223110182) (225188419902, 51548652442) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (225188419902, 51548652442) = (227079313892, 54953179093) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2944 (0,0) = (227079313892, 54953179093) :=
  @joinHigh rowCost 5632 128 2816 (0,0) (225188419902, 51548652442) (227079313892, 54953179093) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (227079313892, 54953179093) = (228859103405, 58437357502) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 3072 (0,0) = (228859103405, 58437357502) :=
  @joinHigh rowCost 5504 128 2944 (0,0) (227079313892, 54953179093) (228859103405, 58437357502) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (228859103405, 58437357502) = (230560284140, 62002480136) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 3200 (0,0) = (230560284140, 62002480136) :=
  @joinHigh rowCost 5376 128 3072 (0,0) (228859103405, 58437357502) (230560284140, 62002480136) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (230560284140, 62002480136) = (232183723217, 65649749393) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 3328 (0,0) = (232183723217, 65649749393) :=
  @joinHigh rowCost 5248 128 3200 (0,0) (230560284140, 62002480136) (232183723217, 65649749393) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (232183723217, 65649749393) = (233735093091, 69380699202) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 3456 (0,0) = (233735093091, 69380699202) :=
  @joinHigh rowCost 5120 128 3328 (0,0) (232183723217, 65649749393) (233735093091, 69380699202) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (233735093091, 69380699202) = (235216713777, 73196758979) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3584 (0,0) = (235216713777, 73196758979) :=
  @joinHigh rowCost 4992 128 3456 (0,0) (233735093091, 69380699202) (235216713777, 73196758979) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (235216713777, 73196758979) = (236630011010, 77099705644) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3712 (0,0) = (236630011010, 77099705644) :=
  @joinHigh rowCost 4864 128 3584 (0,0) (235216713777, 73196758979) (236630011010, 77099705644) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (236630011010, 77099705644) = (237981338456, 81091341730) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3840 (0,0) = (237981338456, 81091341730) :=
  @joinHigh rowCost 4736 128 3712 (0,0) (236630011010, 77099705644) (237981338456, 81091341730) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (237981338456, 81091341730) = (239328568556, 85174016564) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3968 (0,0) = (239328568556, 85174016564) :=
  @joinHigh rowCost 4608 128 3840 (0,0) (237981338456, 81091341730) (239328568556, 85174016564) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (239328568556, 85174016564) = (240775003175, 89352219818) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 4096 (0,0) = (240775003175, 89352219818) :=
  @joinHigh rowCost 4480 128 3968 (0,0) (239328568556, 85174016564) (240775003175, 89352219818) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (240775003175, 89352219818) = (242195871455, 93629713674) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 4224 (0,0) = (242195871455, 93629713674) :=
  @joinHigh rowCost 4352 128 4096 (0,0) (240775003175, 89352219818) (242195871455, 93629713674) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (242195871455, 93629713674) = (243639382284, 98010467333) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 4352 (0,0) = (243639382284, 98010467333) :=
  @joinHigh rowCost 4224 128 4224 (0,0) (242195871455, 93629713674) (243639382284, 98010467333) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (243639382284, 98010467333) = (245093733417, 102498102426) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 4480 (0,0) = (245093733417, 102498102426) :=
  @joinHigh rowCost 4096 128 4352 (0,0) (243639382284, 98010467333) (245093733417, 102498102426) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (245093733417, 102498102426) = (246512393628, 107096333970) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4608 (0,0) = (246512393628, 107096333970) :=
  @joinHigh rowCost 3968 128 4480 (0,0) (245093733417, 102498102426) (246512393628, 107096333970) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (246512393628, 107096333970) = (247904651147, 111809009151) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4736 (0,0) = (247904651147, 111809009151) :=
  @joinHigh rowCost 3840 128 4608 (0,0) (246512393628, 107096333970) (247904651147, 111809009151) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (247904651147, 111809009151) = (249292223282, 116640167660) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4864 (0,0) = (249292223282, 116640167660) :=
  @joinHigh rowCost 3712 128 4736 (0,0) (247904651147, 111809009151) (249292223282, 116640167660) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (249292223282, 116640167660) = (250641083130, 121593938072) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4992 (0,0) = (250641083130, 121593938072) :=
  @joinHigh rowCost 3584 128 4864 (0,0) (249292223282, 116640167660) (250641083130, 121593938072) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (250641083130, 121593938072) = (251954156629, 126674678921) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 5120 (0,0) = (251954156629, 126674678921) :=
  @joinHigh rowCost 3456 128 4992 (0,0) (250641083130, 121593938072) (251954156629, 126674678921) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (251954156629, 126674678921) = (253256857147, 131887115795) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 5248 (0,0) = (253256857147, 131887115795) :=
  @joinHigh rowCost 3328 128 5120 (0,0) (251954156629, 126674678921) (253256857147, 131887115795) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (253256857147, 131887115795) = (254516705329, 137236108145) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 5376 (0,0) = (254516705329, 137236108145) :=
  @joinHigh rowCost 3200 128 5248 (0,0) (253256857147, 131887115795) (254516705329, 137236108145) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (254516705329, 137236108145) = (255744810966, 142726933533) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 5504 (0,0) = (255744810966, 142726933533) :=
  @joinHigh rowCost 3072 128 5376 (0,0) (254516705329, 137236108145) (255744810966, 142726933533) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (255744810966, 142726933533) = (256961452732, 148365191462) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 5632 (0,0) = (256961452732, 148365191462) :=
  @joinHigh rowCost 2944 128 5504 (0,0) (255744810966, 142726933533) (256961452732, 148365191462) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (256961452732, 148365191462) = (258129104405, 154156799277) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 5760 (0,0) = (258129104405, 154156799277) :=
  @joinHigh rowCost 2816 128 5632 (0,0) (256961452732, 148365191462) (258129104405, 154156799277) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (258129104405, 154156799277) = (259275867016, 160108257659) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 5888 (0,0) = (259275867016, 160108257659) :=
  @joinHigh rowCost 2688 128 5760 (0,0) (258129104405, 154156799277) (259275867016, 160108257659) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (259275867016, 160108257659) = (260408962618, 166226403868) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 6016 (0,0) = (260408962618, 166226403868) :=
  @joinHigh rowCost 2560 128 5888 (0,0) (259275867016, 160108257659) (260408962618, 166226403868) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (260408962618, 166226403868) = (261488823231, 172518510618) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 6144 (0,0) = (261488823231, 172518510618) :=
  @joinHigh rowCost 2432 128 6016 (0,0) (260408962618, 166226403868) (261488823231, 172518510618) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (261488823231, 172518510618) = (262558467678, 178992664792) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 6272 (0,0) = (262558467678, 178992664792) :=
  @joinHigh rowCost 2304 128 6144 (0,0) (261488823231, 172518510618) (262558467678, 178992664792) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (262558467678, 178992664792) = (263602608943, 185657326290) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 6400 (0,0) = (263602608943, 185657326290) :=
  @joinHigh rowCost 2176 128 6272 (0,0) (262558467678, 178992664792) (263602608943, 185657326290) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (263602608943, 185657326290) = (264611070982, 192521723089) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6528 (0,0) = (264611070982, 192521723089) :=
  @joinHigh rowCost 2048 128 6400 (0,0) (263602608943, 185657326290) (264611070982, 192521723089) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (264611070982, 192521723089) = (265609772600, 199595925223) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6656 (0,0) = (265609772600, 199595925223) :=
  @joinHigh rowCost 1920 128 6528 (0,0) (264611070982, 192521723089) (265609772600, 199595925223) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (265609772600, 199595925223) = (266571386604, 206890678847) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6784 (0,0) = (266571386604, 206890678847) :=
  @joinHigh rowCost 1792 128 6656 (0,0) (265609772600, 199595925223) (266571386604, 206890678847) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (266571386604, 206890678847) = (267514139076, 214417834608) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6912 (0,0) = (267514139076, 214417834608) :=
  @joinHigh rowCost 1664 128 6784 (0,0) (266571386604, 206890678847) (267514139076, 214417834608) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (267514139076, 214417834608) = (268443083887, 222190182642) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 7040 (0,0) = (268443083887, 222190182642) :=
  @joinHigh rowCost 1536 128 6912 (0,0) (267514139076, 214417834608) (268443083887, 222190182642) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (268443083887, 222190182642) = (269518411515, 230224618093) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 7168 (0,0) = (269518411515, 230224618093) :=
  @joinHigh rowCost 1408 128 7040 (0,0) (268443083887, 222190182642) (269518411515, 230224618093) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (269518411515, 230224618093) = (270784172722, 238543146879) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 7296 (0,0) = (270784172722, 238543146879) :=
  @joinHigh rowCost 1280 128 7168 (0,0) (269518411515, 230224618093) (270784172722, 238543146879) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (270784172722, 238543146879) = (272224870667, 247169548310) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 7424 (0,0) = (272224870667, 247169548310) :=
  @joinHigh rowCost 1152 128 7296 (0,0) (270784172722, 238543146879) (272224870667, 247169548310) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (272224870667, 247169548310) = (273826841673, 256129471467) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7552 (0,0) = (273826841673, 256129471467) :=
  @joinHigh rowCost 1024 128 7424 (0,0) (272224870667, 247169548310) (273826841673, 256129471467) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (273826841673, 256129471467) = (275577429287, 265450733751) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7680 (0,0) = (275577429287, 265450733751) :=
  @joinHigh rowCost 896 128 7552 (0,0) (273826841673, 256129471467) (275577429287, 265450733751) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (275577429287, 265450733751) = (277465311047, 275163667867) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7808 (0,0) = (277465311047, 275163667867) :=
  @joinHigh rowCost 768 128 7680 (0,0) (275577429287, 265450733751) (277465311047, 275163667867) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (277465311047, 275163667867) = (279480023225, 285301525269) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7936 (0,0) = (279480023225, 285301525269) :=
  @joinHigh rowCost 640 128 7808 (0,0) (277465311047, 275163667867) (279480023225, 285301525269) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (279480023225, 285301525269) = (281612062301, 295900951865) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 8064 (0,0) = (281612062301, 295900951865) :=
  @joinHigh rowCost 512 128 7936 (0,0) (279480023225, 285301525269) (281612062301, 295900951865) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (281612062301, 295900951865) = (283852729350, 307002554807) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 8192 (0,0) = (283852729350, 307002554807) :=
  @joinHigh rowCost 384 128 8064 (0,0) (281612062301, 295900951865) (283852729350, 307002554807) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (283852729350, 307002554807) = (286194015575, 318651579810) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 8320 (0,0) = (286194015575, 318651579810) :=
  @joinHigh rowCost 256 128 8192 (0,0) (283852729350, 307002554807) (286194015575, 318651579810) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (286194015575, 318651579810) = (288628491079, 330898727730) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 8448 (0,0) = (288628491079, 330898727730) :=
  @joinHigh rowCost 128 128 8320 (0,0) (286194015575, 318651579810) (288628491079, 330898727730) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (288628491079, 330898727730) = (291149186254, 343801147271) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8576 (0,0) = (291149186254, 343801147271) :=
  @joinHigh rowCost 0 128 8448 (0,0) (288628491079, 330898727730) (291149186254, 343801147271) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465772241 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 578321845213 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 119752264 := by decide +kernel

theorem net_word : ((592465772241*(Y row-256)/Y row:ℕ):ℤ) - 578321845213 -
    squareWords row.lo row.hi row.bits Grid.Q = 710337185 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 308) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^89-1 ≤ n) (upper : n ≤ 2^90-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=89) (upper:=90)
    (by omega : 2^89 ≤ n+1) (by omega : n+1 ≤ 2^90)
  have fit : packetCount (profile4096.row index) ≤ 308 := by decide
  exact @row_from_prefix theta root index 308 checked fit positive n score

end R35

end OppermannP2.HalfGreaves.CachedProfile.Family9600
