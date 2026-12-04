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

namespace R33

abbrev index : Fin 16 := ⟨12, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20233469588 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20233469588 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18840201116 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39073670704 :=
  @joinLow rowCost 1536 0 64 64 20233469588 18840201116 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17464270289 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56537940993 :=
  @joinLow rowCost 1536 0 128 64 39073670704 17464270289 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16469850047 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73007791040 :=
  @joinLow rowCost 1536 0 192 64 56537940993 16469850047 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15130419584 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88138210624 :=
  @joinLow rowCost 1536 0 256 64 73007791040 15130419584 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14002673274 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102140883898 :=
  @joinLow rowCost 1536 0 320 64 88138210624 14002673274 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13239247853 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115380131751 :=
  @joinLow rowCost 1536 0 384 64 102140883898 13239247853 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12383828393 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127763960144 :=
  @joinLow rowCost 1536 0 448 64 115380131751 12383828393 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11680072512 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139444032656 :=
  @joinLow rowCost 1536 0 512 64 127763960144 11680072512 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10969403473 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150413436129 :=
  @joinLow rowCost 1536 0 576 64 139444032656 10969403473 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10344214420 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 160757650549 :=
  @joinLow rowCost 1536 0 640 64 150413436129 10344214420 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9791332663 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 170548983212 :=
  @joinLow rowCost 1536 0 704 64 160757650549 9791332663 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9300611325 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 179849594537 :=
  @joinLow rowCost 1536 0 768 64 170548983212 9300611325 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8831872440 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 188681466977 :=
  @joinLow rowCost 1536 0 832 64 179849594537 8831872440 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8394938153 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 197076405130 :=
  @joinLow rowCost 1536 0 896 64 188681466977 8394938153 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8014857672 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 205091262802 :=
  @joinLow rowCost 1536 0 960 64 197076405130 8014857672 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7674295294 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 212765558096 :=
  @joinLow rowCost 1536 0 1024 64 205091262802 7674295294 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7347995515 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 220113553611 :=
  @joinLow rowCost 1536 0 1088 64 212765558096 7347995515 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7058524221 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 227172077832 :=
  @joinLow rowCost 1536 0 1152 64 220113553611 7058524221 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6798369721 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 233970447553 :=
  @joinLow rowCost 1536 0 1216 64 227172077832 6798369721 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (0, 0) = (103879426940, 907416484) := by decide +kernel

theorem throughHigh8192 : highAcc rowCost 8192 128 (0,0) = (103879426940, 907416484) :=
  high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (103879426940, 907416484) = (110264769870, 2194006989) := by decide +kernel

theorem throughHigh8064 : highAcc rowCost 8064 256 (0,0) = (110264769870, 2194006989) :=
  @joinHigh rowCost 8064 128 128 (0,0) (103879426940, 907416484) (110264769870, 2194006989) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (110264769870, 2194006989) = (121116485573, 3588567254) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 384 (0,0) = (121116485573, 3588567254) :=
  @joinHigh rowCost 7936 128 256 (0,0) (110264769870, 2194006989) (121116485573, 3588567254) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (121116485573, 3588567254) = (141476679355, 5179298769) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 512 (0,0) = (141476679355, 5179298769) :=
  @joinHigh rowCost 7808 128 384 (0,0) (121116485573, 3588567254) (141476679355, 5179298769) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (141476679355, 5179298769) = (151782333427, 7008517317) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 640 (0,0) = (151782333427, 7008517317) :=
  @joinHigh rowCost 7680 128 512 (0,0) (141476679355, 5179298769) (151782333427, 7008517317) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (151782333427, 7008517317) = (163879286496, 8961615924) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 768 (0,0) = (163879286496, 8961615924) :=
  @joinHigh rowCost 7552 128 640 (0,0) (151782333427, 7008517317) (163879286496, 8961615924) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (163879286496, 8961615924) = (169753459344, 11029229198) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 896 (0,0) = (169753459344, 11029229198) :=
  @joinHigh rowCost 7424 128 768 (0,0) (163879286496, 8961615924) (169753459344, 11029229198) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (169753459344, 11029229198) = (177845452395, 13233940411) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 1024 (0,0) = (177845452395, 13233940411) :=
  @joinHigh rowCost 7296 128 896 (0,0) (169753459344, 11029229198) (177845452395, 13233940411) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (177845452395, 13233940411) = (182489802008, 15531594034) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 1152 (0,0) = (182489802008, 15531594034) :=
  @joinHigh rowCost 7168 128 1024 (0,0) (177845452395, 13233940411) (182489802008, 15531594034) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (182489802008, 15531594034) = (187014654317, 17920534774) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1280 (0,0) = (187014654317, 17920534774) :=
  @joinHigh rowCost 7040 128 1152 (0,0) (182489802008, 15531594034) (187014654317, 17920534774) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (187014654317, 17920534774) = (193074621397, 20412839704) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1408 (0,0) = (193074621397, 20412839704) :=
  @joinHigh rowCost 6912 128 1280 (0,0) (187014654317, 17920534774) (193074621397, 20412839704) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (193074621397, 20412839704) = (198408649048, 23013471012) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1536 (0,0) = (198408649048, 23013471012) :=
  @joinHigh rowCost 6784 128 1408 (0,0) (193074621397, 20412839704) (198408649048, 23013471012) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (198408649048, 23013471012) = (203090621331, 25716132728) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1664 (0,0) = (203090621331, 25716132728) :=
  @joinHigh rowCost 6656 128 1536 (0,0) (198408649048, 23013471012) (203090621331, 25716132728) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (203090621331, 25716132728) = (207610655252, 28519205501) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1792 (0,0) = (207610655252, 28519205501) :=
  @joinHigh rowCost 6528 128 1664 (0,0) (203090621331, 25716132728) (207610655252, 28519205501) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (207610655252, 28519205501) = (211429833426, 31415829120) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1920 (0,0) = (211429833426, 31415829120) :=
  @joinHigh rowCost 6400 128 1792 (0,0) (207610655252, 28519205501) (211429833426, 31415829120) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (211429833426, 31415829120) = (214976255445, 34405124219) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 2048 (0,0) = (214976255445, 34405124219) :=
  @joinHigh rowCost 6272 128 1920 (0,0) (211429833426, 31415829120) (214976255445, 34405124219) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (214976255445, 34405124219) = (218152985296, 37483092910) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 2176 (0,0) = (218152985296, 37483092910) :=
  @joinHigh rowCost 6144 128 2048 (0,0) (214976255445, 34405124219) (218152985296, 37483092910) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (218152985296, 37483092910) = (221047289154, 40648633022) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2304 (0,0) = (221047289154, 40648633022) :=
  @joinHigh rowCost 6016 128 2176 (0,0) (218152985296, 37483092910) (221047289154, 40648633022) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (221047289154, 40648633022) = (223710510087, 43900469360) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2432 (0,0) = (223710510087, 43900469360) :=
  @joinHigh rowCost 5888 128 2304 (0,0) (221047289154, 40648633022) (223710510087, 43900469360) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (223710510087, 43900469360) = (226109833497, 47237476228) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2560 (0,0) = (226109833497, 47237476228) :=
  @joinHigh rowCost 5760 128 2432 (0,0) (223710510087, 43900469360) (226109833497, 47237476228) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (226109833497, 47237476228) = (228327416862, 50658964422) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2688 (0,0) = (228327416862, 50658964422) :=
  @joinHigh rowCost 5632 128 2560 (0,0) (226109833497, 47237476228) (228327416862, 50658964422) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (228327416862, 50658964422) = (230365165188, 54164844787) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2816 (0,0) = (230365165188, 54164844787) :=
  @joinHigh rowCost 5504 128 2688 (0,0) (228327416862, 50658964422) (230365165188, 54164844787) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (230365165188, 54164844787) = (232299528005, 57755641846) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2944 (0,0) = (232299528005, 57755641846) :=
  @joinHigh rowCost 5376 128 2816 (0,0) (230365165188, 54164844787) (232299528005, 57755641846) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (232299528005, 57755641846) = (234120232219, 61432189472) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 3072 (0,0) = (234120232219, 61432189472) :=
  @joinHigh rowCost 5248 128 2944 (0,0) (232299528005, 57755641846) (234120232219, 61432189472) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (234120232219, 61432189472) = (235860520557, 65195988755) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 3200 (0,0) = (235860520557, 65195988755) :=
  @joinHigh rowCost 5120 128 3072 (0,0) (234120232219, 61432189472) (235860520557, 65195988755) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (235860520557, 65195988755) = (237521280073, 69048454386) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3328 (0,0) = (237521280073, 69048454386) :=
  @joinHigh rowCost 4992 128 3200 (0,0) (235860520557, 65195988755) (237521280073, 69048454386) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (237521280073, 69048454386) = (239108313622, 72991360549) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3456 (0,0) = (239108313622, 72991360549) :=
  @joinHigh rowCost 4864 128 3328 (0,0) (237521280073, 69048454386) (239108313622, 72991360549) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (239108313622, 72991360549) = (240623994554, 77026381290) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3584 (0,0) = (240623994554, 77026381290) :=
  @joinHigh rowCost 4736 128 3456 (0,0) (239108313622, 72991360549) (240623994554, 77026381290) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (240623994554, 77026381290) = (242069781378, 81155569123) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3712 (0,0) = (242069781378, 81155569123) :=
  @joinHigh rowCost 4608 128 3584 (0,0) (240623994554, 77026381290) (242069781378, 81155569123) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (242069781378, 81155569123) = (243452173823, 85381015965) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3840 (0,0) = (243452173823, 85381015965) :=
  @joinHigh rowCost 4480 128 3712 (0,0) (242069781378, 81155569123) (243452173823, 85381015965) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (243452173823, 85381015965) = (244830374730, 89705406111) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3968 (0,0) = (244830374730, 89705406111) :=
  @joinHigh rowCost 4352 128 3840 (0,0) (243452173823, 85381015965) (244830374730, 89705406111) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (244830374730, 89705406111) = (246310060720, 94133707517) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 4096 (0,0) = (246310060720, 94133707517) :=
  @joinHigh rowCost 4224 128 3968 (0,0) (244830374730, 89705406111) (246310060720, 94133707517) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (246310060720, 94133707517) = (247763592638, 98670137118) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 4224 (0,0) = (247763592638, 98670137118) :=
  @joinHigh rowCost 4096 128 4096 (0,0) (246310060720, 94133707517) (247763592638, 98670137118) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (247763592638, 98670137118) = (249240287624, 103319152262) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4352 (0,0) = (249240287624, 103319152262) :=
  @joinHigh rowCost 3968 128 4224 (0,0) (247763592638, 98670137118) (249240287624, 103319152262) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (249240287624, 103319152262) = (250728072116, 108084863893) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4480 (0,0) = (250728072116, 108084863893) :=
  @joinHigh rowCost 3840 128 4352 (0,0) (249240287624, 103319152262) (250728072116, 108084863893) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (250728072116, 108084863893) = (252179345205, 112971505837) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4608 (0,0) = (252179345205, 112971505837) :=
  @joinHigh rowCost 3712 128 4480 (0,0) (250728072116, 108084863893) (252179345205, 112971505837) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (252179345205, 112971505837) = (253603608644, 117983478239) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4736 (0,0) = (253603608644, 117983478239) :=
  @joinHigh rowCost 3584 128 4608 (0,0) (252179345205, 112971505837) (253603608644, 117983478239) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (253603608644, 117983478239) = (255023078990, 123125414321) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4864 (0,0) = (255023078990, 123125414321) :=
  @joinHigh rowCost 3456 128 4736 (0,0) (253603608644, 117983478239) (255023078990, 123125414321) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (255023078990, 123125414321) = (256402947110, 128402072946) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4992 (0,0) = (256402947110, 128402072946) :=
  @joinHigh rowCost 3328 128 4864 (0,0) (255023078990, 123125414321) (256402947110, 128402072946) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (256402947110, 128402072946) = (257746206207, 133818491918) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 5120 (0,0) = (257746206207, 133818491918) :=
  @joinHigh rowCost 3200 128 4992 (0,0) (256402947110, 128402072946) (257746206207, 133818491918) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (257746206207, 133818491918) = (259078853863, 139380138125) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 5248 (0,0) = (259078853863, 139380138125) :=
  @joinHigh rowCost 3072 128 5120 (0,0) (257746206207, 133818491918) (259078853863, 139380138125) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (259078853863, 139380138125) = (260367664073, 145092663095) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 5376 (0,0) = (260367664073, 145092663095) :=
  @joinHigh rowCost 2944 128 5248 (0,0) (259078853863, 139380138125) (260367664073, 145092663095) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (260367664073, 145092663095) = (261624002023, 150962211185) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 5504 (0,0) = (261624002023, 150962211185) :=
  @joinHigh rowCost 2816 128 5376 (0,0) (260367664073, 145092663095) (261624002023, 150962211185) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (261624002023, 150962211185) = (262868612565, 156995322699) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 5632 (0,0) = (262868612565, 156995322699) :=
  @joinHigh rowCost 2688 128 5504 (0,0) (261624002023, 150962211185) (262868612565, 156995322699) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (262868612565, 156995322699) = (264063106805, 163198935714) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 5760 (0,0) = (264063106805, 163198935714) :=
  @joinHigh rowCost 2560 128 5632 (0,0) (262868612565, 156995322699) (264063106805, 163198935714) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (264063106805, 163198935714) = (265236231775, 169580677805) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 5888 (0,0) = (265236231775, 169580677805) :=
  @joinHigh rowCost 2432 128 5760 (0,0) (264063106805, 163198935714) (265236231775, 169580677805) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (265236231775, 169580677805) = (266395375551, 176148610330) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 6016 (0,0) = (266395375551, 176148610330) :=
  @joinHigh rowCost 2304 128 5888 (0,0) (265236231775, 169580677805) (266395375551, 176148610330) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (266395375551, 176148610330) = (267500060546, 182911343661) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 6144 (0,0) = (267500060546, 182911343661) :=
  @joinHigh rowCost 2176 128 6016 (0,0) (266395375551, 176148610330) (267500060546, 182911343661) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (267500060546, 182911343661) = (268594294521, 189878455614) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6272 (0,0) = (268594294521, 189878455614) :=
  @joinHigh rowCost 2048 128 6144 (0,0) (267500060546, 182911343661) (268594294521, 189878455614) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (268594294521, 189878455614) = (269662439034, 197060030462) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6400 (0,0) = (269662439034, 197060030462) :=
  @joinHigh rowCost 1920 128 6272 (0,0) (268594294521, 189878455614) (269662439034, 197060030462) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (269662439034, 197060030462) = (270694084108, 204467098749) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6528 (0,0) = (270694084108, 204467098749) :=
  @joinHigh rowCost 1792 128 6400 (0,0) (269662439034, 197060030462) (270694084108, 204467098749) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (270694084108, 204467098749) = (271715744384, 212111735515) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6656 (0,0) = (271715744384, 212111735515) :=
  @joinHigh rowCost 1664 128 6528 (0,0) (270694084108, 204467098749) (271715744384, 212111735515) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (271715744384, 212111735515) = (272699464457, 220006901837) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6784 (0,0) = (272699464457, 220006901837) :=
  @joinHigh rowCost 1536 128 6656 (0,0) (271715744384, 212111735515) (272699464457, 220006901837) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (272699464457, 220006901837) = (273663889400, 228166932484) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6912 (0,0) = (273663889400, 228166932484) :=
  @joinHigh rowCost 1408 128 6784 (0,0) (272699464457, 220006901837) (273663889400, 228166932484) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (273663889400, 228166932484) = (274614189264, 236607386765) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 7040 (0,0) = (274614189264, 236607386765) :=
  @joinHigh rowCost 1280 128 6912 (0,0) (273663889400, 228166932484) (274614189264, 236607386765) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (274614189264, 236607386765) = (275714237067, 245348526819) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 7168 (0,0) = (275714237067, 245348526819) :=
  @joinHigh rowCost 1152 128 7040 (0,0) (274614189264, 236607386765) (275714237067, 245348526819) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (275714237067, 245348526819) = (277009096233, 254416478397) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7296 (0,0) = (277009096233, 254416478397) :=
  @joinHigh rowCost 1024 128 7168 (0,0) (275714237067, 245348526819) (277009096233, 254416478397) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (277009096233, 254416478397) = (278482913671, 263839672068) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7424 (0,0) = (278482913671, 263839672068) :=
  @joinHigh rowCost 896 128 7296 (0,0) (277009096233, 254416478397) (278482913671, 263839672068) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (278482913671, 263839672068) = (280121711596, 273649017784) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7552 (0,0) = (280121711596, 273649017784) :=
  @joinHigh rowCost 768 128 7424 (0,0) (278482913671, 263839672068) (280121711596, 273649017784) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (280121711596, 273649017784) = (281912542604, 283878315034) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7680 (0,0) = (281912542604, 283878315034) :=
  @joinHigh rowCost 640 128 7552 (0,0) (280121711596, 273649017784) (281912542604, 283878315034) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (281912542604, 283878315034) = (283843823944, 294564736011) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7808 (0,0) = (283843823944, 294564736011) :=
  @joinHigh rowCost 512 128 7680 (0,0) (281912542604, 283878315034) (283843823944, 294564736011) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (283843823944, 294564736011) = (285904851345, 305749396259) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7936 (0,0) = (285904851345, 305749396259) :=
  @joinHigh rowCost 384 128 7808 (0,0) (283843823944, 294564736011) (285904851345, 305749396259) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (285904851345, 305749396259) = (288085902813, 317478037577) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 8064 (0,0) = (288085902813, 317478037577) :=
  @joinHigh rowCost 256 128 7936 (0,0) (285904851345, 305749396259) (288085902813, 317478037577) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (288085902813, 317478037577) = (290378079450, 329801853766) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 8192 (0,0) = (290378079450, 329801853766) :=
  @joinHigh rowCost 128 128 8064 (0,0) (288085902813, 317478037577) (290378079450, 329801853766) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (290378079450, 329801853766) = (292773188347, 342778494291) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8320 (0,0) = (292773188347, 342778494291) :=
  @joinHigh rowCost 0 128 8192 (0,0) (290378079450, 329801853766) (292773188347, 342778494291) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465680371 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 576782421114 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 122633249 := by decide +kernel

theorem net_word : ((592465680371*(Y row-256)/Y row:ℕ):ℤ) - 576782421114 -
    squareWords row.lo row.hi row.bits Grid.Q = 1940725309 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 300) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^87-1 ≤ n) (upper : n ≤ 2^88-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=87) (upper:=88)
    (by omega : 2^87 ≤ n+1) (by omega : n+1 ≤ 2^88)
  have fit : packetCount (profile4096.row index) ≤ 300 := by decide
  exact @row_from_prefix theta root index 300 checked fit positive n score

end R33

end OppermannP2.HalfGreaves.CachedProfile.Family9600
