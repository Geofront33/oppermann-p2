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

namespace R26

abbrev index : Fin 16 := ⟨5, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19950707825 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19950707825 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18576303625 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38527011450 :=
  @joinLow rowCost 1536 0 64 64 19950707825 18576303625 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17220065438 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55747076888 :=
  @joinLow rowCost 1536 0 128 64 38527011450 17220065438 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16241384424 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 71988461312 :=
  @joinLow rowCost 1536 0 192 64 55747076888 16241384424 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14924187112 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86912648424 :=
  @joinLow rowCost 1536 0 256 64 71988461312 14924187112 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13817520946 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100730169370 :=
  @joinLow rowCost 1536 0 320 64 86912648424 13817520946 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13072512342 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 113802681712 :=
  @joinLow rowCost 1536 0 384 64 100730169370 13072512342 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12239113175 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 126041794887 :=
  @joinLow rowCost 1536 0 448 64 113802681712 12239113175 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11557723247 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 137599518134 :=
  @joinLow rowCost 1536 0 512 64 126041794887 11557723247 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10871369937 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 148470888071 :=
  @joinLow rowCost 1536 0 576 64 137599518134 10871369937 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10271231973 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 158742120044 :=
  @joinLow rowCost 1536 0 640 64 148470888071 10271231973 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9744270714 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 168486390758 :=
  @joinLow rowCost 1536 0 704 64 158742120044 9744270714 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9280517456 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 177766908214 :=
  @joinLow rowCost 1536 0 768 64 168486390758 9280517456 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8839902727 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 186606810941 :=
  @joinLow rowCost 1536 0 832 64 177766908214 8839902727 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8432052997 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 195038863938 :=
  @joinLow rowCost 1536 0 896 64 186606810941 8432052997 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8082158430 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 203121022368 :=
  @joinLow rowCost 1536 0 960 64 195038863938 8082158430 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7773047951 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 210894070319 :=
  @joinLow rowCost 1536 0 1024 64 203121022368 7773047951 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7479217630 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 218373287949 :=
  @joinLow rowCost 1536 0 1088 64 210894070319 7479217630 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7223581372 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225596869321 :=
  @joinLow rowCost 1536 0 1152 64 218373287949 7223581372 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6998737122 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232595606443 :=
  @joinLow rowCost 1536 0 1216 64 225596869321 6998737122 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (0, 0) = (112968876797, 1073798163) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 128 (0,0) = (112968876797, 1073798163) :=
  high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (112968876797, 1073798163) = (119912937234, 2597742726) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 256 (0,0) = (119912937234, 2597742726) :=
  @joinHigh rowCost 7168 128 128 (0,0) (112968876797, 1073798163) (119912937234, 2597742726) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (119912937234, 2597742726) = (131714178061, 4251330095) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 384 (0,0) = (131714178061, 4251330095) :=
  @joinHigh rowCost 7040 128 256 (0,0) (119912937234, 2597742726) (131714178061, 4251330095) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (131714178061, 4251330095) = (153855888798, 6139583402) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 512 (0,0) = (153855888798, 6139583402) :=
  @joinHigh rowCost 6912 128 384 (0,0) (131714178061, 4251330095) (153855888798, 6139583402) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (153855888798, 6139583402) = (165063287602, 8313314716) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 640 (0,0) = (165063287602, 8313314716) :=
  @joinHigh rowCost 6784 128 512 (0,0) (153855888798, 6139583402) (165063287602, 8313314716) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (165063287602, 8313314716) = (178218724064, 10636913930) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 768 (0,0) = (178218724064, 10636913930) :=
  @joinHigh rowCost 6656 128 640 (0,0) (165063287602, 8313314716) (178218724064, 10636913930) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (178218724064, 10636913930) = (184606887037, 13099617494) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 896 (0,0) = (184606887037, 13099617494) :=
  @joinHigh rowCost 6528 128 768 (0,0) (178218724064, 10636913930) (184606887037, 13099617494) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (184606887037, 13099617494) = (193406929479, 15728763519) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1024 (0,0) = (193406929479, 15728763519) :=
  @joinHigh rowCost 6400 128 896 (0,0) (184606887037, 13099617494) (193406929479, 15728763519) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (193406929479, 15728763519) = (198457659684, 18472119726) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1152 (0,0) = (198457659684, 18472119726) :=
  @joinHigh rowCost 6272 128 1024 (0,0) (193406929479, 15728763519) (198457659684, 18472119726) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (198457659684, 18472119726) = (203378436570, 21328076779) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1280 (0,0) = (203378436570, 21328076779) :=
  @joinHigh rowCost 6144 128 1152 (0,0) (198457659684, 18472119726) (203378436570, 21328076779) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (203378436570, 21328076779) = (209968650770, 24311481457) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1408 (0,0) = (209968650770, 24311481457) :=
  @joinHigh rowCost 6016 128 1280 (0,0) (203378436570, 21328076779) (209968650770, 24311481457) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (209968650770, 24311481457) = (215769405840, 27428715543) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1536 (0,0) = (215769405840, 27428715543) :=
  @joinHigh rowCost 5888 128 1408 (0,0) (209968650770, 24311481457) (215769405840, 27428715543) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (215769405840, 27428715543) = (220861050698, 30672696735) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1664 (0,0) = (220861050698, 30672696735) :=
  @joinHigh rowCost 5760 128 1536 (0,0) (215769405840, 27428715543) (220861050698, 30672696735) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (220861050698, 30672696735) = (225776587587, 34041954779) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1792 (0,0) = (225776587587, 34041954779) :=
  @joinHigh rowCost 5632 128 1664 (0,0) (220861050698, 30672696735) (225776587587, 34041954779) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (225776587587, 34041954779) = (229929943851, 37528722415) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1920 (0,0) = (229929943851, 37528722415) :=
  @joinHigh rowCost 5504 128 1792 (0,0) (225776587587, 34041954779) (229929943851, 37528722415) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (229929943851, 37528722415) = (233786677796, 41132428809) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2048 (0,0) = (233786677796, 41132428809) :=
  @joinHigh rowCost 5376 128 1920 (0,0) (229929943851, 37528722415) (233786677796, 41132428809) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (233786677796, 41132428809) = (237241371510, 44848756243) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2176 (0,0) = (237241371510, 44848756243) :=
  @joinHigh rowCost 5248 128 2048 (0,0) (233786677796, 41132428809) (237241371510, 44848756243) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (237241371510, 44848756243) = (240388926955, 48676889859) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2304 (0,0) = (240388926955, 48676889859) :=
  @joinHigh rowCost 5120 128 2176 (0,0) (237241371510, 44848756243) (240388926955, 48676889859) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (240388926955, 48676889859) = (243285179720, 52615824245) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2432 (0,0) = (243285179720, 52615824245) :=
  @joinHigh rowCost 4992 128 2304 (0,0) (240388926955, 48676889859) (243285179720, 52615824245) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (243285179720, 52615824245) = (245894443927, 56664753845) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2560 (0,0) = (245894443927, 56664753845) :=
  @joinHigh rowCost 4864 128 2432 (0,0) (243285179720, 52615824245) (245894443927, 56664753845) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (245894443927, 56664753845) = (248306065837, 60823425304) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2688 (0,0) = (248306065837, 60823425304) :=
  @joinHigh rowCost 4736 128 2560 (0,0) (245894443927, 56664753845) (248306065837, 60823425304) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (248306065837, 60823425304) = (250522117141, 65092340956) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2816 (0,0) = (250522117141, 65092340956) :=
  @joinHigh rowCost 4608 128 2688 (0,0) (248306065837, 60823425304) (250522117141, 65092340956) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (250522117141, 65092340956) = (252625736705, 69472783371) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2944 (0,0) = (252625736705, 69472783371) :=
  @joinHigh rowCost 4480 128 2816 (0,0) (250522117141, 65092340956) (252625736705, 69472783371) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (252625736705, 69472783371) = (254605752538, 73966450787) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3072 (0,0) = (254605752538, 73966450787) :=
  @joinHigh rowCost 4352 128 2944 (0,0) (252625736705, 69472783371) (254605752538, 73966450787) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (254605752538, 73966450787) = (256498316105, 78575901417) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3200 (0,0) = (256498316105, 78575901417) :=
  @joinHigh rowCost 4224 128 3072 (0,0) (254605752538, 73966450787) (256498316105, 78575901417) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (256498316105, 78575901417) = (258304392079, 83303638374) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3328 (0,0) = (258304392079, 83303638374) :=
  @joinHigh rowCost 4096 128 3200 (0,0) (256498316105, 78575901417) (258304392079, 83303638374) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (258304392079, 83303638374) = (260030291064, 88152660963) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3456 (0,0) = (260030291064, 88152660963) :=
  @joinHigh rowCost 3968 128 3328 (0,0) (258304392079, 83303638374) (260030291064, 88152660963) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (260030291064, 88152660963) = (261678594077, 93125906320) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3584 (0,0) = (261678594077, 93125906320) :=
  @joinHigh rowCost 3840 128 3456 (0,0) (260030291064, 88152660963) (261678594077, 93125906320) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (261678594077, 93125906320) = (263250887249, 98226844058) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3712 (0,0) = (263250887249, 98226844058) :=
  @joinHigh rowCost 3712 128 3584 (0,0) (261678594077, 93125906320) (263250887249, 98226844058) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (263250887249, 98226844058) = (264754239032, 103459066187) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3840 (0,0) = (264754239032, 103459066187) :=
  @joinHigh rowCost 3584 128 3712 (0,0) (263250887249, 98226844058) (264754239032, 103459066187) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (264754239032, 103459066187) = (266253032518, 108826980183) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3968 (0,0) = (266253032518, 108826980183) :=
  @joinHigh rowCost 3456 128 3840 (0,0) (264754239032, 103459066187) (266253032518, 108826980183) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (266253032518, 108826980183) = (267862191032, 114337927564) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4096 (0,0) = (267862191032, 114337927564) :=
  @joinHigh rowCost 3328 128 3968 (0,0) (266253032518, 108826980183) (267862191032, 114337927564) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (267862191032, 114337927564) = (269442906994, 119998434513) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4224 (0,0) = (269442906994, 119998434513) :=
  @joinHigh rowCost 3200 128 4096 (0,0) (267862191032, 114337927564) (269442906994, 119998434513) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (269442906994, 119998434513) = (271048812791, 125815453600) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4352 (0,0) = (271048812791, 125815453600) :=
  @joinHigh rowCost 3072 128 4224 (0,0) (269442906994, 119998434513) (271048812791, 125815453600) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (271048812791, 125815453600) = (272666778426, 131795641640) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4480 (0,0) = (272666778426, 131795641640) :=
  @joinHigh rowCost 2944 128 4352 (0,0) (271048812791, 125815453600) (272666778426, 131795641640) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (272666778426, 131795641640) = (274245037911, 137945957436) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4608 (0,0) = (274245037911, 137945957436) :=
  @joinHigh rowCost 2816 128 4480 (0,0) (272666778426, 131795641640) (274245037911, 137945957436) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (274245037911, 137945957436) = (275793924401, 144273732159) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4736 (0,0) = (275793924401, 144273732159) :=
  @joinHigh rowCost 2688 128 4608 (0,0) (274245037911, 137945957436) (275793924401, 144273732159) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (275793924401, 144273732159) = (277337598402, 150786772114) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4864 (0,0) = (277337598402, 150786772114) :=
  @joinHigh rowCost 2560 128 4736 (0,0) (275793924401, 144273732159) (277337598402, 150786772114) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (277337598402, 150786772114) = (278838204982, 157493243418) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4992 (0,0) = (278838204982, 157493243418) :=
  @joinHigh rowCost 2432 128 4864 (0,0) (277337598402, 150786772114) (278838204982, 157493243418) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (278838204982, 157493243418) = (280298999250, 164401889558) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 5120 (0,0) = (280298999250, 164401889558) :=
  @joinHigh rowCost 2304 128 4992 (0,0) (278838204982, 157493243418) (280298999250, 164401889558) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (280298999250, 164401889558) = (281748253576, 171522251403) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 5248 (0,0) = (281748253576, 171522251403) :=
  @joinHigh rowCost 2176 128 5120 (0,0) (280298999250, 164401889558) (281748253576, 171522251403) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (281748253576, 171522251403) = (283149834679, 178864387534) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 5376 (0,0) = (283149834679, 178864387534) :=
  @joinHigh rowCost 2048 128 5248 (0,0) (281748253576, 171522251403) (283149834679, 178864387534) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (283149834679, 178864387534) = (284516102200, 186439305571) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 5504 (0,0) = (284516102200, 186439305571) :=
  @joinHigh rowCost 1920 128 5376 (0,0) (283149834679, 178864387534) (284516102200, 186439305571) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (284516102200, 186439305571) = (285869616164, 194258882122) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 5632 (0,0) = (285869616164, 194258882122) :=
  @joinHigh rowCost 1792 128 5504 (0,0) (284516102200, 186439305571) (285869616164, 194258882122) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (285869616164, 194258882122) = (287168628651, 202335914305) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 5760 (0,0) = (287168628651, 202335914305) :=
  @joinHigh rowCost 1664 128 5632 (0,0) (285869616164, 194258882122) (287168628651, 202335914305) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (287168628651, 202335914305) = (288444402055, 210684558225) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 5888 (0,0) = (288444402055, 210684558225) :=
  @joinHigh rowCost 1536 128 5760 (0,0) (287168628651, 202335914305) (288444402055, 210684558225) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (288444402055, 210684558225) = (289704970912, 219320065691) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6016 (0,0) = (289704970912, 219320065691) :=
  @joinHigh rowCost 1408 128 5888 (0,0) (288444402055, 210684558225) (289704970912, 219320065691) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (289704970912, 219320065691) = (290906315844, 228259012616) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6144 (0,0) = (290906315844, 228259012616) :=
  @joinHigh rowCost 1280 128 6016 (0,0) (289704970912, 219320065691) (290906315844, 228259012616) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (290906315844, 228259012616) = (292096295292, 237519948422) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6272 (0,0) = (292096295292, 237519948422) :=
  @joinHigh rowCost 1152 128 6144 (0,0) (290906315844, 228259012616) (292096295292, 237519948422) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (292096295292, 237519948422) = (293257902449, 247122900558) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6400 (0,0) = (293257902449, 247122900558) :=
  @joinHigh rowCost 1024 128 6272 (0,0) (292096295292, 237519948422) (293257902449, 247122900558) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (293257902449, 247122900558) = (294379816467, 257090091219) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6528 (0,0) = (294379816467, 257090091219) :=
  @joinHigh rowCost 896 128 6400 (0,0) (293257902449, 247122900558) (294379816467, 257090091219) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (294379816467, 257090091219) = (295490872018, 267446235063) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6656 (0,0) = (295490872018, 267446235063) :=
  @joinHigh rowCost 768 128 6528 (0,0) (294379816467, 257090091219) (295490872018, 267446235063) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (295490872018, 267446235063) = (296560667597, 278218520038) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6784 (0,0) = (296560667597, 278218520038) :=
  @joinHigh rowCost 640 128 6656 (0,0) (295490872018, 267446235063) (296560667597, 278218520038) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (296560667597, 278218520038) = (297609479722, 289437505989) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6912 (0,0) = (297609479722, 289437505989) :=
  @joinHigh rowCost 512 128 6784 (0,0) (296560667597, 278218520038) (297609479722, 289437505989) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (297609479722, 289437505989) = (298642930824, 301137213182) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7040 (0,0) = (298642930824, 301137213182) :=
  @joinHigh rowCost 384 128 6912 (0,0) (297609479722, 289437505989) (298642930824, 301137213182) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (298642930824, 301137213182) = (299839232810, 313360339425) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7168 (0,0) = (299839232810, 313360339425) :=
  @joinHigh rowCost 256 128 7040 (0,0) (298642930824, 301137213182) (299839232810, 313360339425) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (299839232810, 313360339425) = (301247392153, 326160494574) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7296 (0,0) = (301247392153, 326160494574) :=
  @joinHigh rowCost 128 128 7168 (0,0) (299839232810, 313360339425) (301247392153, 326160494574) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (301247392153, 326160494574) = (302850168617, 339597937242) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7424 (0,0) = (302850168617, 339597937242) :=
  @joinHigh rowCost 0 128 7296 (0,0) (301247392153, 326160494574) (302850168617, 339597937242) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592464432294 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 572228175281 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 134127152 := by decide +kernel

theorem net_word : ((592464432294*(Y row-256)/Y row:ℕ):ℤ) - 572228175281 -
    squareWords row.lo row.hi row.bits Grid.Q = 5290519053 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 272) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^80-1 ≤ n) (upper : n ≤ 2^81-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=80) (upper:=81)
    (by omega : 2^80 ≤ n+1) (by omega : n+1 ≤ 2^81)
  have fit : packetCount (profile4096.row index) ≤ 272 := by decide
  exact @row_from_prefix theta root index 272 checked fit positive n score

end R26

end OppermannP2.HalfGreaves.CachedProfile.Family9600
