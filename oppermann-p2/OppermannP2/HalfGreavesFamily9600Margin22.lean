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

namespace R22

abbrev index : Fin 16 := ⟨1, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19767292705 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19767292705 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18406323493 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38173616198 :=
  @joinLow rowCost 1536 0 64 64 19767292705 18406323493 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17064544978 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55238161176 :=
  @joinLow rowCost 1536 0 128 64 38173616198 17064544978 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16098465001 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 71336626177 :=
  @joinLow rowCost 1536 0 192 64 55238161176 16098465001 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14798732193 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86135358370 :=
  @joinLow rowCost 1536 0 256 64 71336626177 14798732193 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13709419984 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 99844778354 :=
  @joinLow rowCost 1536 0 320 64 86135358370 13709419984 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 12980607628 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 112825385982 :=
  @joinLow rowCost 1536 0 384 64 99844778354 12980607628 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12165696939 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 124991082921 :=
  @joinLow rowCost 1536 0 448 64 112825385982 12165696939 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11503206961 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 136494289882 :=
  @joinLow rowCost 1536 0 512 64 124991082921 11503206961 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10836981920 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 147331271802 :=
  @joinLow rowCost 1536 0 576 64 136494289882 10836981920 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10257602699 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 157588874501 :=
  @joinLow rowCost 1536 0 640 64 147331271802 10257602699 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9752156660 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 167341031161 :=
  @joinLow rowCost 1536 0 704 64 157588874501 9752156660 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9310817325 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 176651848486 :=
  @joinLow rowCost 1536 0 768 64 167341031161 9310817325 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8893443164 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 185545291650 :=
  @joinLow rowCost 1536 0 832 64 176651848486 8893443164 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8509587200 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 194054878850 :=
  @joinLow rowCost 1536 0 896 64 185545291650 8509587200 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8184742147 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 202239620997 :=
  @joinLow rowCost 1536 0 960 64 194054878850 8184742147 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7901829235 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 210141450232 :=
  @joinLow rowCost 1536 0 1024 64 202239620997 7901829235 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7635027441 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 217776477673 :=
  @joinLow rowCost 1536 0 1088 64 210141450232 7635027441 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7407735884 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225184213557 :=
  @joinLow rowCost 1536 0 1152 64 217776477673 7407735884 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7212677346 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232396890903 :=
  @joinLow rowCost 1536 0 1216 64 225184213557 7212677346 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (0, 0) = (118914607155, 1190265856) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 128 (0,0) = (118914607155, 1190265856) :=
  high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (118914607155, 1190265856) = (126224144457, 2880555085) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 256 (0,0) = (126224144457, 2880555085) :=
  @joinHigh rowCost 6656 128 128 (0,0) (118914607155, 1190265856) (126224144457, 2880555085) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (126224144457, 2880555085) = (138646503222, 4715916599) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 384 (0,0) = (138646503222, 4715916599) :=
  @joinHigh rowCost 6528 128 256 (0,0) (126224144457, 2880555085) (138646503222, 4715916599) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (138646503222, 4715916599) = (161953567156, 6813243308) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 512 (0,0) = (161953567156, 6813243308) :=
  @joinHigh rowCost 6400 128 384 (0,0) (138646503222, 4715916599) (161953567156, 6813243308) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (161953567156, 6813243308) = (173750829054, 9229404238) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 640 (0,0) = (173750829054, 9229404238) :=
  @joinHigh rowCost 6272 128 512 (0,0) (161953567156, 6813243308) (173750829054, 9229404238) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (173750829054, 9229404238) = (187598656910, 11814097941) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 768 (0,0) = (187598656910, 11814097941) :=
  @joinHigh rowCost 6144 128 640 (0,0) (173750829054, 9229404238) (187598656910, 11814097941) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (187598656910, 11814097941) = (194323038986, 14555637052) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 896 (0,0) = (194323038986, 14555637052) :=
  @joinHigh rowCost 6016 128 768 (0,0) (187598656910, 11814097941) (194323038986, 14555637052) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (194323038986, 14555637052) = (203586241557, 17484787344) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1024 (0,0) = (203586241557, 17484787344) :=
  @joinHigh rowCost 5888 128 896 (0,0) (194323038986, 14555637052) (203586241557, 17484787344) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (203586241557, 17484787344) = (208902799667, 20543678988) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1152 (0,0) = (208902799667, 20543678988) :=
  @joinHigh rowCost 5760 128 1024 (0,0) (203586241557, 17484787344) (208902799667, 20543678988) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (208902799667, 20543678988) = (214082564810, 23730800075) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1280 (0,0) = (214082564810, 23730800075) :=
  @joinHigh rowCost 5632 128 1152 (0,0) (208902799667, 20543678988) (214082564810, 23730800075) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (214082564810, 23730800075) = (221019632389, 27063034415) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1408 (0,0) = (221019632389, 27063034415) :=
  @joinHigh rowCost 5504 128 1280 (0,0) (214082564810, 23730800075) (221019632389, 27063034415) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (221019632389, 27063034415) = (227125690358, 30547852211) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1536 (0,0) = (227125690358, 30547852211) :=
  @joinHigh rowCost 5376 128 1408 (0,0) (221019632389, 27063034415) (227125690358, 30547852211) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (227125690358, 30547852211) = (232485316524, 34177697511) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1664 (0,0) = (232485316524, 34177697511) :=
  @joinHigh rowCost 5248 128 1536 (0,0) (227125690358, 30547852211) (232485316524, 34177697511) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (232485316524, 34177697511) = (237659565881, 37951296103) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1792 (0,0) = (237659565881, 37951296103) :=
  @joinHigh rowCost 5120 128 1664 (0,0) (232485316524, 34177697511) (237659565881, 37951296103) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (237659565881, 37951296103) = (242031519843, 41860326252) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1920 (0,0) = (242031519843, 41860326252) :=
  @joinHigh rowCost 4992 128 1792 (0,0) (237659565881, 37951296103) (242031519843, 41860326252) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (242031519843, 41860326252) = (246091239786, 45904535512) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2048 (0,0) = (246091239786, 45904535512) :=
  @joinHigh rowCost 4864 128 1920 (0,0) (242031519843, 41860326252) (246091239786, 45904535512) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (246091239786, 45904535512) = (249727759484, 50079479856) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2176 (0,0) = (249727759484, 50079479856) :=
  @joinHigh rowCost 4736 128 2048 (0,0) (246091239786, 45904535512) (249727759484, 50079479856) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (249727759484, 50079479856) = (253040975742, 54384659531) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2304 (0,0) = (253040975742, 54384659531) :=
  @joinHigh rowCost 4608 128 2176 (0,0) (249727759484, 50079479856) (253040975742, 54384659531) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (253040975742, 54384659531) = (256089662863, 58819379122) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2432 (0,0) = (256089662863, 58819379122) :=
  @joinHigh rowCost 4480 128 2304 (0,0) (253040975742, 54384659531) (256089662863, 58819379122) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (256089662863, 58819379122) = (258836256766, 63383187461) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2560 (0,0) = (258836256766, 63383187461) :=
  @joinHigh rowCost 4352 128 2432 (0,0) (256089662863, 58819379122) (258836256766, 63383187461) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (258836256766, 63383187461) = (261374806144, 68076278384) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2688 (0,0) = (261374806144, 68076278384) :=
  @joinHigh rowCost 4224 128 2560 (0,0) (258836256766, 63383187461) (261374806144, 68076278384) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (261374806144, 68076278384) = (263707491728, 72899724632) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2816 (0,0) = (263707491728, 72899724632) :=
  @joinHigh rowCost 4096 128 2688 (0,0) (261374806144, 68076278384) (263707491728, 72899724632) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (263707491728, 72899724632) = (265921828111, 77855512426) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2944 (0,0) = (265921828111, 77855512426) :=
  @joinHigh rowCost 3968 128 2816 (0,0) (263707491728, 72899724632) (265921828111, 77855512426) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (265921828111, 77855512426) = (268006055304, 82946135045) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3072 (0,0) = (268006055304, 82946135045) :=
  @joinHigh rowCost 3840 128 2944 (0,0) (265921828111, 77855512426) (268006055304, 82946135045) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (268006055304, 82946135045) = (269998227479, 88175102465) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3200 (0,0) = (269998227479, 88175102465) :=
  @joinHigh rowCost 3712 128 3072 (0,0) (268006055304, 82946135045) (269998227479, 88175102465) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (269998227479, 88175102465) = (271899360083, 93545910623) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3328 (0,0) = (271899360083, 93545910623) :=
  @joinHigh rowCost 3584 128 3200 (0,0) (269998227479, 88175102465) (271899360083, 93545910623) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (271899360083, 93545910623) = (273716095857, 99062672152) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3456 (0,0) = (273716095857, 99062672152) :=
  @joinHigh rowCost 3456 128 3328 (0,0) (271899360083, 93545910623) (273716095857, 99062672152) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (273716095857, 99062672152) = (275451151660, 104729488013) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3584 (0,0) = (275451151660, 104729488013) :=
  @joinHigh rowCost 3328 128 3456 (0,0) (273716095857, 99062672152) (275451151660, 104729488013) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (275451151660, 104729488013) = (277106197104, 110551130565) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3712 (0,0) = (277106197104, 110551130565) :=
  @joinHigh rowCost 3200 128 3584 (0,0) (275451151660, 104729488013) (277106197104, 110551130565) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (277106197104, 110551130565) = (278688672665, 116532584419) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3840 (0,0) = (278688672665, 116532584419) :=
  @joinHigh rowCost 3072 128 3712 (0,0) (277106197104, 110551130565) (278688672665, 116532584419) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (278688672665, 116532584419) = (280266350019, 122679847723) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3968 (0,0) = (280266350019, 122679847723) :=
  @joinHigh rowCost 2944 128 3840 (0,0) (278688672665, 116532584419) (280266350019, 122679847723) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (280266350019, 122679847723) = (281960201087, 129002376305) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4096 (0,0) = (281960201087, 129002376305) :=
  @joinHigh rowCost 2816 128 3968 (0,0) (280266350019, 122679847723) (281960201087, 129002376305) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (281960201087, 129002376305) = (283624112625, 135508807460) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4224 (0,0) = (283624112625, 135508807460) :=
  @joinHigh rowCost 2688 128 4096 (0,0) (281960201087, 129002376305) (283624112625, 135508807460) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (283624112625, 135508807460) = (285314539780, 142208394701) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4352 (0,0) = (285314539780, 142208394701) :=
  @joinHigh rowCost 2560 128 4224 (0,0) (283624112625, 135508807460) (285314539780, 142208394701) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (285314539780, 142208394701) = (287017661501, 149110190158) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4480 (0,0) = (287017661501, 149110190158) :=
  @joinHigh rowCost 2432 128 4352 (0,0) (285314539780, 142208394701) (287017661501, 149110190158) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (287017661501, 149110190158) = (288678987274, 156223746724) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4608 (0,0) = (288678987274, 156223746724) :=
  @joinHigh rowCost 2304 128 4480 (0,0) (287017661501, 149110190158) (288678987274, 156223746724) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (288678987274, 156223746724) = (290309394106, 163559218178) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4736 (0,0) = (290309394106, 163559218178) :=
  @joinHigh rowCost 2176 128 4608 (0,0) (288678987274, 156223746724) (290309394106, 163559218178) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (290309394106, 163559218178) = (291934314107, 171127500469) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4864 (0,0) = (291934314107, 171127500469) :=
  @joinHigh rowCost 2048 128 4736 (0,0) (290309394106, 163559218178) (291934314107, 171127500469) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (291934314107, 171127500469) = (293513899981, 178940123124) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4992 (0,0) = (293513899981, 178940123124) :=
  @joinHigh rowCost 1920 128 4864 (0,0) (291934314107, 171127500469) (293513899981, 178940123124) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (293513899981, 178940123124) = (295051578158, 187009531153) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 5120 (0,0) = (295051578158, 187009531153) :=
  @joinHigh rowCost 1792 128 4992 (0,0) (293513899981, 178940123124) (295051578158, 187009531153) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (295051578158, 187009531153) = (296577109028, 195349377658) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 5248 (0,0) = (296577109028, 195349377658) :=
  @joinHigh rowCost 1664 128 5120 (0,0) (295051578158, 187009531153) (296577109028, 195349377658) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (296577109028, 195349377658) = (298052457557, 203974237979) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 5376 (0,0) = (298052457557, 203974237979) :=
  @joinHigh rowCost 1536 128 5248 (0,0) (296577109028, 195349377658) (298052457557, 203974237979) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (298052457557, 203974237979) = (299490633894, 212900162929) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 5504 (0,0) = (299490633894, 212900162929) :=
  @joinHigh rowCost 1408 128 5376 (0,0) (298052457557, 203974237979) (299490633894, 212900162929) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (299490633894, 212900162929) = (300915385436, 222144643073) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 5632 (0,0) = (300915385436, 222144643073) :=
  @joinHigh rowCost 1280 128 5504 (0,0) (299490633894, 212900162929) (300915385436, 222144643073) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (300915385436, 222144643073) = (302282767001, 231726736229) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 5760 (0,0) = (302282767001, 231726736229) :=
  @joinHigh rowCost 1152 128 5632 (0,0) (300915385436, 222144643073) (302282767001, 231726736229) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (302282767001, 231726736229) = (303625686374, 241667668363) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 5888 (0,0) = (303625686374, 241667668363) :=
  @joinHigh rowCost 1024 128 5760 (0,0) (302282767001, 231726736229) (303625686374, 241667668363) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (303625686374, 241667668363) = (304952600960, 251990619116) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6016 (0,0) = (304952600960, 251990619116) :=
  @joinHigh rowCost 896 128 5888 (0,0) (303625686374, 241667668363) (304952600960, 251990619116) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (304952600960, 251990619116) = (306217174572, 262721107561) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6144 (0,0) = (306217174572, 262721107561) :=
  @joinHigh rowCost 768 128 6016 (0,0) (304952600960, 251990619116) (306217174572, 262721107561) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (306217174572, 262721107561) = (307469784518, 273887913839) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6272 (0,0) = (307469784518, 273887913839) :=
  @joinHigh rowCost 640 128 6144 (0,0) (306217174572, 262721107561) (307469784518, 273887913839) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (307469784518, 273887913839) = (308692528894, 285522657631) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6400 (0,0) = (308692528894, 285522657631) :=
  @joinHigh rowCost 512 128 6272 (0,0) (307469784518, 273887913839) (308692528894, 285522657631) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (308692528894, 285522657631) = (309873491018, 297660871590) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6528 (0,0) = (309873491018, 297660871590) :=
  @joinHigh rowCost 384 128 6400 (0,0) (308692528894, 285522657631) (309873491018, 297660871590) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (309873491018, 297660871590) = (311043023177, 310342628834) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6656 (0,0) = (311043023177, 310342628834) :=
  @joinHigh rowCost 256 128 6528 (0,0) (309873491018, 297660871590) (311043023177, 310342628834) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (311043023177, 310342628834) = (312169123786, 323612845506) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6784 (0,0) = (312169123786, 323612845506) :=
  @joinHigh rowCost 128 128 6656 (0,0) (311043023177, 310342628834) (312169123786, 323612845506) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (312169123786, 323612845506) = (313273136550, 337522793461) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6912 (0,0) = (313273136550, 337522793461) :=
  @joinHigh rowCost 0 128 6784 (0,0) (312169123786, 323612845506) (313273136550, 337522793461) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592461631587 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 569955507849 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 144277016 := by decide +kernel

theorem net_word : ((592461631587*(Y row-256)/Y row:ℕ):ℤ) - 569955507849 -
    squareWords row.lo row.hi row.bits Grid.Q = 6770751153 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 256) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^76-1 ≤ n) (upper : n ≤ 2^77-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=76) (upper:=77)
    (by omega : 2^76 ≤ n+1) (by omega : n+1 ≤ 2^77)
  have fit : packetCount (profile4096.row index) ≤ 256 := by decide
  exact @row_from_prefix theta root index 256 checked fit positive n score

end R22

end OppermannP2.HalfGreaves.CachedProfile.Family9600
