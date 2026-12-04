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

namespace R28

abbrev index : Fin 16 := ⟨7, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20036225293 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20036225293 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18655947366 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38692172659 :=
  @joinLow rowCost 1536 0 64 64 20036225293 18655947366 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17293508516 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55985681175 :=
  @joinLow rowCost 1536 0 128 64 38692172659 17293508516 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16309712573 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72295393748 :=
  @joinLow rowCost 1536 0 192 64 55985681175 16309712573 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14985330493 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87280724241 :=
  @joinLow rowCost 1536 0 256 64 72295393748 14985330493 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13871685641 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101152409882 :=
  @joinLow rowCost 1536 0 320 64 87280724241 13871685641 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13120335673 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114272745555 :=
  @joinLow rowCost 1536 0 384 64 101152409882 13120335673 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12279488354 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 126552233909 :=
  @joinLow rowCost 1536 0 448 64 114272745555 12279488354 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11590525139 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 138142759048 :=
  @joinLow rowCost 1536 0 512 64 126552233909 11590525139 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10896028290 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 149038787338 :=
  @joinLow rowCost 1536 0 576 64 138142759048 10896028290 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10287501970 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 159326289308 :=
  @joinLow rowCost 1536 0 640 64 149038787338 10287501970 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9751846336 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 169078135644 :=
  @joinLow rowCost 1536 0 704 64 159326289308 9751846336 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9279036945 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 178357172589 :=
  @joinLow rowCost 1536 0 768 64 169078135644 9279036945 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8829002426 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 187186175015 :=
  @joinLow rowCost 1536 0 832 64 178357172589 8829002426 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8411421953 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 195597596968 :=
  @joinLow rowCost 1536 0 896 64 187186175015 8411421953 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8051406183 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 203649003151 :=
  @joinLow rowCost 1536 0 960 64 195597596968 8051406183 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7731736384 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 211380739535 :=
  @joinLow rowCost 1536 0 1024 64 203649003151 7731736384 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7427012692 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 218807752227 :=
  @joinLow rowCost 1536 0 1088 64 211380739535 7427012692 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7160003802 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225967756029 :=
  @joinLow rowCost 1536 0 1152 64 218807752227 7160003802 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6923268684 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232891024713 :=
  @joinLow rowCost 1536 0 1216 64 225967756029 6923268684 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (0, 0) = (110213538339, 1021872844) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 128 (0,0) = (110213538339, 1021872844) :=
  high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (110213538339, 1021872844) = (116988231448, 2471706340) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 256 (0,0) = (116988231448, 2471706340) :=
  @joinHigh rowCost 7424 128 128 (0,0) (110213538339, 1021872844) (116988231448, 2471706340) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (116988231448, 2471706340) = (128501637133, 4044371079) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 384 (0,0) = (128501637133, 4044371079) :=
  @joinHigh rowCost 7296 128 256 (0,0) (116988231448, 2471706340) (128501637133, 4044371079) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (128501637133, 4044371079) = (150103306145, 5839623010) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 512 (0,0) = (150103306145, 5839623010) :=
  @joinHigh rowCost 7168 128 384 (0,0) (128501637133, 4044371079) (150103306145, 5839623010) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (150103306145, 5839623010) = (161037353758, 7905602567) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 640 (0,0) = (161037353758, 7905602567) :=
  @joinHigh rowCost 7040 128 512 (0,0) (150103306145, 5839623010) (161037353758, 7905602567) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (161037353758, 7905602567) = (173871925917, 10113252563) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 768 (0,0) = (173871925917, 10113252563) :=
  @joinHigh rowCost 6912 128 640 (0,0) (161037353758, 7905602567) (173871925917, 10113252563) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (173871925917, 10113252563) = (180104280036, 12452235854) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 896 (0,0) = (180104280036, 12452235854) :=
  @joinHigh rowCost 6784 128 768 (0,0) (173871925917, 10113252563) (180104280036, 12452235854) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (180104280036, 12452235854) = (188689687297, 14948388614) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1024 (0,0) = (188689687297, 14948388614) :=
  @joinHigh rowCost 6656 128 896 (0,0) (180104280036, 12452235854) (188689687297, 14948388614) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (188689687297, 14948388614) = (193617228960, 17551996470) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1152 (0,0) = (193617228960, 17551996470) :=
  @joinHigh rowCost 6528 128 1024 (0,0) (188689687297, 14948388614) (193617228960, 17551996470) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (193617228960, 17551996470) = (198417986897, 20261424050) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1280 (0,0) = (198417986897, 20261424050) :=
  @joinHigh rowCost 6400 128 1152 (0,0) (193617228960, 17551996470) (198417986897, 20261424050) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (198417986897, 20261424050) = (204847464165, 23090636062) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1408 (0,0) = (204847464165, 23090636062) :=
  @joinHigh rowCost 6272 128 1280 (0,0) (198417986897, 20261424050) (204847464165, 23090636062) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (204847464165, 23090636062) = (210506737405, 26045554285) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1536 (0,0) = (210506737405, 26045554285) :=
  @joinHigh rowCost 6144 128 1408 (0,0) (204847464165, 23090636062) (210506737405, 26045554285) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (210506737405, 26045554285) = (215474195803, 29119328224) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1664 (0,0) = (215474195803, 29119328224) :=
  @joinHigh rowCost 6016 128 1536 (0,0) (210506737405, 26045554285) (215474195803, 29119328224) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (215474195803, 29119328224) = (220269841548, 32310424823) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1792 (0,0) = (220269841548, 32310424823) :=
  @joinHigh rowCost 5888 128 1664 (0,0) (215474195803, 29119328224) (220269841548, 32310424823) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (220269841548, 32310424823) = (224321896440, 35611345799) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1920 (0,0) = (224321896440, 35611345799) :=
  @joinHigh rowCost 5760 128 1792 (0,0) (220269841548, 32310424823) (224321896440, 35611345799) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (224321896440, 35611345799) = (228084563704, 39021405993) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2048 (0,0) = (228084563704, 39021405993) :=
  @joinHigh rowCost 5632 128 1920 (0,0) (224321896440, 35611345799) (228084563704, 39021405993) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (228084563704, 39021405993) = (231454996595, 42536370460) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2176 (0,0) = (231454996595, 42536370460) :=
  @joinHigh rowCost 5504 128 2048 (0,0) (228084563704, 39021405993) (231454996595, 42536370460) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (231454996595, 42536370460) = (234525782395, 46155314776) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2304 (0,0) = (234525782395, 46155314776) :=
  @joinHigh rowCost 5376 128 2176 (0,0) (231454996595, 42536370460) (234525782395, 46155314776) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (234525782395, 46155314776) = (237351394848, 49877128242) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2432 (0,0) = (237351394848, 49877128242) :=
  @joinHigh rowCost 5248 128 2304 (0,0) (234525782395, 46155314776) (237351394848, 49877128242) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (237351394848, 49877128242) = (239897018466, 53700882814) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2560 (0,0) = (239897018466, 53700882814) :=
  @joinHigh rowCost 5120 128 2432 (0,0) (237351394848, 49877128242) (239897018466, 53700882814) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (239897018466, 53700882814) = (242249820329, 57626164564) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2688 (0,0) = (242249820329, 57626164564) :=
  @joinHigh rowCost 4992 128 2560 (0,0) (239897018466, 53700882814) (242249820329, 57626164564) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (242249820329, 57626164564) = (244411821601, 61653264296) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2816 (0,0) = (244411821601, 61653264296) :=
  @joinHigh rowCost 4864 128 2688 (0,0) (242249820329, 57626164564) (244411821601, 61653264296) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (244411821601, 61653264296) = (246464133371, 65783198279) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2944 (0,0) = (246464133371, 65783198279) :=
  @joinHigh rowCost 4736 128 2816 (0,0) (244411821601, 61653264296) (246464133371, 65783198279) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (246464133371, 65783198279) = (248395856135, 70017362459) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3072 (0,0) = (248395856135, 70017362459) :=
  @joinHigh rowCost 4608 128 2944 (0,0) (246464133371, 65783198279) (248395856135, 70017362459) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (248395856135, 70017362459) = (250242259615, 74357948977) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3200 (0,0) = (250242259615, 74357948977) :=
  @joinHigh rowCost 4480 128 3072 (0,0) (248395856135, 70017362459) (250242259615, 74357948977) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (250242259615, 74357948977) = (252004284955, 78807082000) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3328 (0,0) = (252004284955, 78807082000) :=
  @joinHigh rowCost 4352 128 3200 (0,0) (250242259615, 74357948977) (252004284955, 78807082000) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (252004284955, 78807082000) = (253688088843, 83367335157) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3456 (0,0) = (253688088843, 83367335157) :=
  @joinHigh rowCost 4224 128 3328 (0,0) (252004284955, 78807082000) (253688088843, 83367335157) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (253688088843, 83367335157) = (255296189344, 88041204205) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3584 (0,0) = (255296189344, 88041204205) :=
  @joinHigh rowCost 4096 128 3456 (0,0) (253688088843, 83367335157) (255296189344, 88041204205) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (255296189344, 88041204205) = (256830133902, 92831664285) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3712 (0,0) = (256830133902, 92831664285) :=
  @joinHigh rowCost 3968 128 3584 (0,0) (255296189344, 88041204205) (256830133902, 92831664285) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (256830133902, 92831664285) = (258296818568, 97741781913) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3840 (0,0) = (258296818568, 97741781913) :=
  @joinHigh rowCost 3840 128 3712 (0,0) (256830133902, 92831664285) (258296818568, 97741781913) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (258296818568, 97741781913) = (259759056115, 102775362728) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3968 (0,0) = (259759056115, 102775362728) :=
  @joinHigh rowCost 3712 128 3840 (0,0) (258296818568, 97741781913) (259759056115, 102775362728) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (259759056115, 102775362728) = (261328966861, 107938932052) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4096 (0,0) = (261328966861, 107938932052) :=
  @joinHigh rowCost 3584 128 3968 (0,0) (259759056115, 102775362728) (261328966861, 107938932052) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (261328966861, 107938932052) = (262871128774, 113238213497) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4224 (0,0) = (262871128774, 113238213497) :=
  @joinHigh rowCost 3456 128 4096 (0,0) (261328966861, 107938932052) (262871128774, 113238213497) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (262871128774, 113238213497) = (264437866137, 118679289630) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4352 (0,0) = (264437866137, 118679289630) :=
  @joinHigh rowCost 3328 128 4224 (0,0) (262871128774, 113238213497) (264437866137, 118679289630) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (264437866137, 118679289630) = (266016369196, 124267922297) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4480 (0,0) = (266016369196, 124267922297) :=
  @joinHigh rowCost 3200 128 4352 (0,0) (264437866137, 118679289630) (266016369196, 124267922297) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (266016369196, 124267922297) = (267556134547, 130010108090) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4608 (0,0) = (267556134547, 130010108090) :=
  @joinHigh rowCost 3072 128 4480 (0,0) (266016369196, 124267922297) (267556134547, 130010108090) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (267556134547, 130010108090) = (269067243318, 135912138626) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4736 (0,0) = (269067243318, 135912138626) :=
  @joinHigh rowCost 2944 128 4608 (0,0) (267556134547, 130010108090) (269067243318, 135912138626) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (269067243318, 135912138626) = (270573266733, 141980690149) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4864 (0,0) = (270573266733, 141980690149) :=
  @joinHigh rowCost 2816 128 4736 (0,0) (269067243318, 135912138626) (270573266733, 141980690149) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (270573266733, 141980690149) = (272037273154, 148222708979) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4992 (0,0) = (272037273154, 148222708979) :=
  @joinHigh rowCost 2688 128 4864 (0,0) (270573266733, 141980690149) (272037273154, 148222708979) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (272037273154, 148222708979) = (273462438293, 154645606162) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 5120 (0,0) = (273462438293, 154645606162) :=
  @joinHigh rowCost 2560 128 4992 (0,0) (272037273154, 148222708979) (273462438293, 154645606162) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (273462438293, 154645606162) = (274876344952, 161257452246) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 5248 (0,0) = (274876344952, 161257452246) :=
  @joinHigh rowCost 2432 128 5120 (0,0) (273462438293, 154645606162) (274876344952, 161257452246) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (274876344952, 161257452246) = (276243741150, 168066706149) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 5376 (0,0) = (276243741150, 168066706149) :=
  @joinHigh rowCost 2304 128 5248 (0,0) (274876344952, 161257452246) (276243741150, 168066706149) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (276243741150, 168066706149) = (277576685073, 175082602952) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 5504 (0,0) = (277576685073, 175082602952) :=
  @joinHigh rowCost 2176 128 5376 (0,0) (276243741150, 168066706149) (277576685073, 175082602952) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (277576685073, 175082602952) = (278897186502, 182315064171) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 5632 (0,0) = (278897186502, 182315064171) :=
  @joinHigh rowCost 2048 128 5504 (0,0) (277576685073, 175082602952) (278897186502, 182315064171) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (278897186502, 182315064171) = (280164515757, 189774728232) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 5760 (0,0) = (280164515757, 189774728232) :=
  @joinHigh rowCost 1920 128 5632 (0,0) (278897186502, 182315064171) (280164515757, 189774728232) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (280164515757, 189774728232) = (281409172737, 197473334847) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 5888 (0,0) = (281409172737, 197473334847) :=
  @joinHigh rowCost 1792 128 5760 (0,0) (280164515757, 189774728232) (281409172737, 197473334847) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (281409172737, 197473334847) = (282638996012, 205423457325) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6016 (0,0) = (282638996012, 205423457325) :=
  @joinHigh rowCost 1664 128 5888 (0,0) (281409172737, 197473334847) (282638996012, 205423457325) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (282638996012, 205423457325) = (283811039848, 213638685328) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6144 (0,0) = (283811039848, 213638685328) :=
  @joinHigh rowCost 1536 128 6016 (0,0) (282638996012, 205423457325) (283811039848, 213638685328) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (283811039848, 213638685328) = (284971995407, 222134187472) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6272 (0,0) = (284971995407, 222134187472) :=
  @joinHigh rowCost 1408 128 6144 (0,0) (283811039848, 213638685328) (284971995407, 222134187472) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (284971995407, 222134187472) = (286105270682, 230926215018) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6400 (0,0) = (286105270682, 230926215018) :=
  @joinHigh rowCost 1280 128 6272 (0,0) (284971995407, 222134187472) (286105270682, 230926215018) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (286105270682, 230926215018) = (287199820943, 240032711313) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6528 (0,0) = (287199820943, 240032711313) :=
  @joinHigh rowCost 1152 128 6400 (0,0) (286105270682, 230926215018) (287199820943, 240032711313) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (287199820943, 240032711313) = (288283777578, 249473523967) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6656 (0,0) = (288283777578, 249473523967) :=
  @joinHigh rowCost 1024 128 6528 (0,0) (287199820943, 240032711313) (288283777578, 249473523967) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (288283777578, 249473523967) = (289327480583, 259270315978) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6784 (0,0) = (289327480583, 259270315978) :=
  @joinHigh rowCost 896 128 6656 (0,0) (288283777578, 249473523967) (289327480583, 259270315978) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (289327480583, 259270315978) = (290350711924, 269447296899) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6912 (0,0) = (290350711924, 269447296899) :=
  @joinHigh rowCost 768 128 6784 (0,0) (289327480583, 259270315978) (290350711924, 269447296899) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (290350711924, 269447296899) = (291358956902, 280031194637) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7040 (0,0) = (291358956902, 280031194637) :=
  @joinHigh rowCost 640 128 6912 (0,0) (290350711924, 269447296899) (291358956902, 280031194637) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (291358956902, 280031194637) = (292526080791, 291055829746) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7168 (0,0) = (292526080791, 291055829746) :=
  @joinHigh rowCost 512 128 7040 (0,0) (291358956902, 280031194637) (292526080791, 291055829746) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (292526080791, 291055829746) = (293899894783, 302563912149) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7296 (0,0) = (293899894783, 302563912149) :=
  @joinHigh rowCost 384 128 7168 (0,0) (292526080791, 291055829746) (293899894783, 302563912149) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (293899894783, 302563912149) = (295463579139, 314602933071) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7424 (0,0) = (295463579139, 314602933071) :=
  @joinHigh rowCost 256 128 7296 (0,0) (293899894783, 302563912149) (295463579139, 314602933071) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (295463579139, 314602933071) = (297202303767, 327225788316) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7552 (0,0) = (297202303767, 327225788316) :=
  @joinHigh rowCost 128 128 7424 (0,0) (295463579139, 314602933071) (297202303767, 327225788316) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (297202303767, 327225788316) = (299102331787, 340491803842) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7680 (0,0) = (299102331787, 340491803842) :=
  @joinHigh rowCost 0 128 7552 (0,0) (297202303767, 327225788316) (299102331787, 340491803842) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465044665 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 573417031577 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 130881333 := by decide +kernel

theorem net_word : ((592465044665*(Y row-256)/Y row:ℕ):ℤ) - 573417031577 -
    squareWords row.lo row.hi row.bits Grid.Q = 4466764811 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 280) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^82-1 ≤ n) (upper : n ≤ 2^83-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=82) (upper:=83)
    (by omega : 2^82 ≤ n+1) (by omega : n+1 ≤ 2^83)
  have fit : packetCount (profile4096.row index) ≤ 280 := by decide
  exact @row_from_prefix theta root index 280 checked fit positive n score

end R28

end OppermannP2.HalfGreaves.CachedProfile.Family9600
