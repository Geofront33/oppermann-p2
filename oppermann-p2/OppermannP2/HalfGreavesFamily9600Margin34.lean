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

namespace R34

abbrev index : Fin 16 := ⟨13, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20270289093 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20270289093 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18874652639 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39144941732 :=
  @joinLow rowCost 1536 0 64 64 20270289093 18874652639 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17496289574 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56641231306 :=
  @joinLow rowCost 1536 0 128 64 39144941732 17496289574 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16500015076 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73141246382 :=
  @joinLow rowCost 1536 0 192 64 56641231306 16500015076 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15157947028 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88299193410 :=
  @joinLow rowCost 1536 0 256 64 73141246382 15157947028 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14027796358 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102326989768 :=
  @joinLow rowCost 1536 0 320 64 88299193410 14027796358 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13262430990 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115589420758 :=
  @joinLow rowCost 1536 0 384 64 102326989768 13262430990 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12404662222 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127994082980 :=
  @joinLow rowCost 1536 0 448 64 115589420758 12404662222 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11698540450 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139692623430 :=
  @joinLow rowCost 1536 0 512 64 127994082980 11698540450 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10985235607 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150677859037 :=
  @joinLow rowCost 1536 0 576 64 139692623430 10985235607 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10357321064 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161035180101 :=
  @joinLow rowCost 1536 0 640 64 150677859037 10357321064 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9801618137 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 170836798238 :=
  @joinLow rowCost 1536 0 704 64 161035180101 9801618137 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9307964864 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 180144763102 :=
  @joinLow rowCost 1536 0 768 64 170836798238 9307964864 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8836156523 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 188980919625 :=
  @joinLow rowCost 1536 0 832 64 180144763102 8836156523 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8396046695 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 197376966320 :=
  @joinLow rowCost 1536 0 896 64 188980919625 8396046695 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8012682575 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 205389648895 :=
  @joinLow rowCost 1536 0 960 64 197376966320 8012682575 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7668705497 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 213058354392 :=
  @joinLow rowCost 1536 0 1024 64 205389648895 7668705497 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7338875640 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 220397230032 :=
  @joinLow rowCost 1536 0 1088 64 213058354392 7338875640 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7045740262 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 227442970294 :=
  @joinLow rowCost 1536 0 1152 64 220397230032 7045740262 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6781774224 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 234224744518 :=
  @joinLow rowCost 1536 0 1216 64 227442970294 6781774224 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (0, 0) = (102698978907, 886842316) := by decide +kernel

theorem throughHigh8320 : highAcc rowCost 8320 128 (0,0) = (102698978907, 886842316) :=
  high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (102698978907, 886842316) = (109011761122, 2144106472) := by decide +kernel

theorem throughHigh8192 : highAcc rowCost 8192 256 (0,0) = (109011761122, 2144106472) :=
  @joinHigh rowCost 8192 128 128 (0,0) (102698978907, 886842316) (109011761122, 2144106472) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (109011761122, 2144106472) = (119740161874, 3506691912) := by decide +kernel

theorem throughHigh8064 : highAcc rowCost 8064 384 (0,0) = (119740161874, 3506691912) :=
  @joinHigh rowCost 8064 128 256 (0,0) (109011761122, 2144106472) (119740161874, 3506691912) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (119740161874, 3506691912) = (139868989817, 5060731461) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 512 (0,0) = (139868989817, 5060731461) :=
  @joinHigh rowCost 7936 128 384 (0,0) (119740161874, 3506691912) (139868989817, 5060731461) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (139868989817, 5060731461) = (150057534183, 6847503464) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 640 (0,0) = (150057534183, 6847503464) :=
  @joinHigh rowCost 7808 128 512 (0,0) (139868989817, 5060731461) (150057534183, 6847503464) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (150057534183, 6847503464) = (162017021877, 8754999250) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 768 (0,0) = (162017021877, 8754999250) :=
  @joinHigh rowCost 7680 128 640 (0,0) (150057534183, 6847503464) (162017021877, 8754999250) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (162017021877, 8754999250) = (167824442761, 10774032744) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 896 (0,0) = (167824442761, 10774032744) :=
  @joinHigh rowCost 7552 128 768 (0,0) (162017021877, 8754999250) (167824442761, 10774032744) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (167824442761, 10774032744) = (175824481345, 12926611021) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 1024 (0,0) = (175824481345, 12926611021) :=
  @joinHigh rowCost 7424 128 896 (0,0) (167824442761, 10774032744) (175824481345, 12926611021) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (175824481345, 12926611021) = (180416054258, 15169578937) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 1152 (0,0) = (180416054258, 15169578937) :=
  @joinHigh rowCost 7296 128 1024 (0,0) (175824481345, 12926611021) (180416054258, 15169578937) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (180416054258, 15169578937) = (184889487791, 17501283060) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 1280 (0,0) = (184889487791, 17501283060) :=
  @joinHigh rowCost 7168 128 1152 (0,0) (180416054258, 15169578937) (184889487791, 17501283060) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (184889487791, 17501283060) = (190880591609, 19933469404) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1408 (0,0) = (190880591609, 19933469404) :=
  @joinHigh rowCost 7040 128 1280 (0,0) (184889487791, 17501283060) (190880591609, 19933469404) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (190880591609, 19933469404) = (196154005309, 22470935544) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1536 (0,0) = (196154005309, 22470935544) :=
  @joinHigh rowCost 6912 128 1408 (0,0) (190880591609, 19933469404) (196154005309, 22470935544) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (196154005309, 22470935544) = (200782773362, 25107491417) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1664 (0,0) = (200782773362, 25107491417) :=
  @joinHigh rowCost 6784 128 1536 (0,0) (196154005309, 22470935544) (200782773362, 25107491417) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (200782773362, 25107491417) = (205251443261, 27841509608) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1792 (0,0) = (205251443261, 27841509608) :=
  @joinHigh rowCost 6656 128 1664 (0,0) (200782773362, 25107491417) (205251443261, 27841509608) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (205251443261, 27841509608) = (209027221682, 30666250997) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1920 (0,0) = (209027221682, 30666250997) :=
  @joinHigh rowCost 6528 128 1792 (0,0) (205251443261, 27841509608) (209027221682, 30666250997) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (209027221682, 30666250997) = (212533343451, 33580809519) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 2048 (0,0) = (212533343451, 33580809519) :=
  @joinHigh rowCost 6400 128 1920 (0,0) (209027221682, 30666250997) (212533343451, 33580809519) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (212533343451, 33580809519) = (215673974100, 36581237561) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 2176 (0,0) = (215673974100, 36581237561) :=
  @joinHigh rowCost 6272 128 2048 (0,0) (212533343451, 33580809519) (215673974100, 36581237561) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (215673974100, 36581237561) = (218535388141, 39666409997) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 2304 (0,0) = (218535388141, 39666409997) :=
  @joinHigh rowCost 6144 128 2176 (0,0) (215673974100, 36581237561) (218535388141, 39666409997) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (218535388141, 39666409997) = (221168345200, 42835031510) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2432 (0,0) = (221168345200, 42835031510) :=
  @joinHigh rowCost 6016 128 2304 (0,0) (218535388141, 39666409997) (221168345200, 42835031510) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (221168345200, 42835031510) = (223540403570, 46085950955) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2560 (0,0) = (223540403570, 46085950955) :=
  @joinHigh rowCost 5888 128 2432 (0,0) (221168345200, 42835031510) (223540403570, 46085950955) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (223540403570, 46085950955) = (225732787125, 49418440580) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2688 (0,0) = (225732787125, 49418440580) :=
  @joinHigh rowCost 5760 128 2560 (0,0) (223540403570, 46085950955) (225732787125, 49418440580) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (225732787125, 49418440580) = (227747379219, 52832354912) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2816 (0,0) = (227747379219, 52832354912) :=
  @joinHigh rowCost 5632 128 2688 (0,0) (225732787125, 49418440580) (227747379219, 52832354912) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (227747379219, 52832354912) = (229659760641, 56328143206) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2944 (0,0) = (229659760641, 56328143206) :=
  @joinHigh rowCost 5504 128 2816 (0,0) (227747379219, 52832354912) (229659760641, 56328143206) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (229659760641, 56328143206) = (231459775035, 59906552663) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 3072 (0,0) = (231459775035, 59906552663) :=
  @joinHigh rowCost 5376 128 2944 (0,0) (229659760641, 56328143206) (231459775035, 59906552663) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (231459775035, 59906552663) = (233180287369, 63568976049) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 3200 (0,0) = (233180287369, 63568976049) :=
  @joinHigh rowCost 5248 128 3072 (0,0) (231459775035, 59906552663) (233180287369, 63568976049) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (233180287369, 63568976049) = (234822174618, 67316717696) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 3328 (0,0) = (234822174618, 67316717696) :=
  @joinHigh rowCost 5120 128 3200 (0,0) (233180287369, 63568976049) (234822174618, 67316717696) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (234822174618, 67316717696) = (236391173694, 71151426986) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3456 (0,0) = (236391173694, 71151426986) :=
  @joinHigh rowCost 4992 128 3328 (0,0) (234822174618, 67316717696) (236391173694, 71151426986) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (236391173694, 71151426986) = (237889630979, 75074650731) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3584 (0,0) = (237889630979, 75074650731) :=
  @joinHigh rowCost 4864 128 3456 (0,0) (236391173694, 71151426986) (237889630979, 75074650731) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (237889630979, 75074650731) = (239318988408, 79088298182) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3712 (0,0) = (239318988408, 79088298182) :=
  @joinHigh rowCost 4736 128 3584 (0,0) (237889630979, 75074650731) (239318988408, 79088298182) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (239318988408, 79088298182) = (240685671847, 83194310697) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3840 (0,0) = (240685671847, 83194310697) :=
  @joinHigh rowCost 4608 128 3712 (0,0) (239318988408, 79088298182) (240685671847, 83194310697) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (240685671847, 83194310697) = (242048211380, 87395198476) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3968 (0,0) = (242048211380, 87395198476) :=
  @joinHigh rowCost 4480 128 3840 (0,0) (240685671847, 83194310697) (242048211380, 87395198476) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (242048211380, 87395198476) = (243511082757, 91695681827) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 4096 (0,0) = (243511082757, 91695681827) :=
  @joinHigh rowCost 4352 128 3968 (0,0) (242048211380, 87395198476) (243511082757, 91695681827) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (243511082757, 91695681827) = (244948097267, 96099741669) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 4224 (0,0) = (244948097267, 96099741669) :=
  @joinHigh rowCost 4224 128 4096 (0,0) (243511082757, 91695681827) (244948097267, 96099741669) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (244948097267, 96099741669) = (246408011628, 100611581877) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 4352 (0,0) = (246408011628, 100611581877) :=
  @joinHigh rowCost 4096 128 4224 (0,0) (244948097267, 96099741669) (246408011628, 100611581877) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (246408011628, 100611581877) = (247878889478, 105235058868) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4480 (0,0) = (247878889478, 105235058868) :=
  @joinHigh rowCost 3968 128 4352 (0,0) (246408011628, 100611581877) (247878889478, 105235058868) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (247878889478, 105235058868) = (249313670828, 109974136353) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4608 (0,0) = (249313670828, 109974136353) :=
  @joinHigh rowCost 3840 128 4480 (0,0) (247878889478, 105235058868) (249313670828, 109974136353) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (249313670828, 109974136353) = (250721749455, 114832926349) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4736 (0,0) = (250721749455, 114832926349) :=
  @joinHigh rowCost 3712 128 4608 (0,0) (249313670828, 109974136353) (250721749455, 114832926349) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (250721749455, 114832926349) = (252125089456, 119815752588) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4864 (0,0) = (252125089456, 119815752588) :=
  @joinHigh rowCost 3584 128 4736 (0,0) (250721749455, 114832926349) (252125089456, 119815752588) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (252125089456, 119815752588) = (253489277257, 124927044916) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4992 (0,0) = (253489277257, 124927044916) :=
  @joinHigh rowCost 3456 128 4864 (0,0) (252125089456, 119815752588) (253489277257, 124927044916) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (253489277257, 124927044916) = (254817272045, 130171486280) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 5120 (0,0) = (254817272045, 130171486280) :=
  @joinHigh rowCost 3328 128 4992 (0,0) (253489277257, 124927044916) (254817272045, 130171486280) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (254817272045, 130171486280) = (256134775978, 135554156069) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 5248 (0,0) = (256134775978, 135554156069) :=
  @joinHigh rowCost 3200 128 5120 (0,0) (254817272045, 130171486280) (256134775978, 135554156069) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (256134775978, 135554156069) = (257408940617, 141080291319) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 5376 (0,0) = (257408940617, 141080291319) :=
  @joinHigh rowCost 3072 128 5248 (0,0) (256134775978, 135554156069) (257408940617, 141080291319) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (257408940617, 141080291319) = (258651002000, 146755582472) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 5504 (0,0) = (258651002000, 146755582472) :=
  @joinHigh rowCost 2944 128 5376 (0,0) (257408940617, 141080291319) (258651002000, 146755582472) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (258651002000, 146755582472) = (259881469240, 152586076709) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 5632 (0,0) = (259881469240, 152586076709) :=
  @joinHigh rowCost 2816 128 5504 (0,0) (258651002000, 146755582472) (259881469240, 152586076709) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (259881469240, 152586076709) = (261062389682, 158578176541) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 5760 (0,0) = (261062389682, 158578176541) :=
  @joinHigh rowCost 2688 128 5632 (0,0) (259881469240, 152586076709) (261062389682, 158578176541) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (261062389682, 158578176541) = (262222183687, 164738917831) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 5888 (0,0) = (262222183687, 164738917831) :=
  @joinHigh rowCost 2560 128 5760 (0,0) (261062389682, 158578176541) (262222183687, 164738917831) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (262222183687, 164738917831) = (263368155375, 171075718435) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 6016 (0,0) = (263368155375, 171075718435) :=
  @joinHigh rowCost 2432 128 5888 (0,0) (262222183687, 164738917831) (263368155375, 171075718435) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (263368155375, 171075718435) = (264460287131, 177596484717) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 6144 (0,0) = (264460287131, 177596484717) :=
  @joinHigh rowCost 2304 128 6016 (0,0) (263368155375, 171075718435) (264460287131, 177596484717) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (264460287131, 177596484717) = (265542086629, 184310009204) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 6272 (0,0) = (265542086629, 184310009204) :=
  @joinHigh rowCost 2176 128 6144 (0,0) (264460287131, 177596484717) (265542086629, 184310009204) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (265542086629, 184310009204) = (266598093136, 191225519331) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6400 (0,0) = (266598093136, 191225519331) :=
  @joinHigh rowCost 2048 128 6272 (0,0) (265542086629, 184310009204) (266598093136, 191225519331) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (266598093136, 191225519331) = (267618014970, 198353093759) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6528 (0,0) = (267618014970, 198353093759) :=
  @joinHigh rowCost 1920 128 6400 (0,0) (266598093136, 191225519331) (267618014970, 198353093759) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (267618014970, 198353093759) = (268628065471, 205703747483) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6656 (0,0) = (268628065471, 205703747483) :=
  @joinHigh rowCost 1792 128 6528 (0,0) (267618014970, 198353093759) (268628065471, 205703747483) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (268628065471, 205703747483) = (269600606906, 213289268761) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6784 (0,0) = (269600606906, 213289268761) :=
  @joinHigh rowCost 1664 128 6656 (0,0) (268628065471, 205703747483) (269600606906, 213289268761) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (269600606906, 213289268761) = (270554072475, 221122675334) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6912 (0,0) = (270554072475, 221122675334) :=
  @joinHigh rowCost 1536 128 6784 (0,0) (269600606906, 213289268761) (270554072475, 221122675334) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (270554072475, 221122675334) = (271493573477, 229218055985) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 7040 (0,0) = (271493573477, 229218055985) :=
  @joinHigh rowCost 1408 128 6912 (0,0) (270554072475, 221122675334) (271493573477, 229218055985) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (271493573477, 229218055985) = (272581120737, 237593885871) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 7168 (0,0) = (272581120737, 237593885871) :=
  @joinHigh rowCost 1280 128 7040 (0,0) (271493573477, 229218055985) (272581120737, 237593885871) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (272581120737, 237593885871) = (273861265594, 246274105057) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 7296 (0,0) = (273861265594, 246274105057) :=
  @joinHigh rowCost 1152 128 7168 (0,0) (272581120737, 237593885871) (273861265594, 246274105057) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (273861265594, 246274105057) = (275318335107, 255284671678) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7424 (0,0) = (275318335107, 255284671678) :=
  @joinHigh rowCost 1024 128 7296 (0,0) (273861265594, 246274105057) (275318335107, 255284671678) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (275318335107, 255284671678) = (276938510328, 264653693191) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7552 (0,0) = (276938510328, 264653693191) :=
  @joinHigh rowCost 896 128 7424 (0,0) (275318335107, 255284671678) (276938510328, 264653693191) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (276938510328, 264653693191) = (278708990983, 274411775295) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7680 (0,0) = (278708990983, 274411775295) :=
  @joinHigh rowCost 768 128 7552 (0,0) (276938510328, 264653693191) (278708990983, 274411775295) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (278708990983, 274411775295) = (280618325945, 284592429999) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7808 (0,0) = (280618325945, 284592429999) :=
  @joinHigh rowCost 640 128 7680 (0,0) (278708990983, 274411775295) (280618325945, 284592429999) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (280618325945, 284592429999) = (282655932579, 295232553831) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7936 (0,0) = (282655932579, 295232553831) :=
  @joinHigh rowCost 512 128 7808 (0,0) (280618325945, 284592429999) (282655932579, 295232553831) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (282655932579, 295232553831) = (284812199372, 306372995748) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 8064 (0,0) = (284812199372, 306372995748) :=
  @joinHigh rowCost 384 128 7936 (0,0) (282655932579, 295232553831) (284812199372, 306372995748) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (284812199372, 306372995748) = (287078328547, 318059238658) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 8192 (0,0) = (287078328547, 318059238658) :=
  @joinHigh rowCost 256 128 8064 (0,0) (284812199372, 306372995748) (287078328547, 318059238658) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (287078328547, 318059238658) = (289446220298, 330342220565) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 8320 (0,0) = (289446220298, 330342220565) :=
  @joinHigh rowCost 128 128 8192 (0,0) (287078328547, 318059238658) (289446220298, 330342220565) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (289446220298, 330342220565) = (291908360295, 343279333118) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8448 (0,0) = (291908360295, 343279333118) :=
  @joinHigh rowCost 0 128 8320 (0,0) (289446220298, 330342220565) (291908360295, 343279333118) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465732595 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 577537458011 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 121242668 := by decide +kernel

theorem net_word : ((592465732595*(Y row-256)/Y row:ℕ):ℤ) - 577537458011 -
    squareWords row.lo row.hi row.bits Grid.Q = 1341901629 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 304) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^88-1 ≤ n) (upper : n ≤ 2^89-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=88) (upper:=89)
    (by omega : 2^88 ≤ n+1) (by omega : n+1 ≤ 2^89)
  have fit : packetCount (profile4096.row index) ≤ 304 := by decide
  exact @row_from_prefix theta root index 304 checked fit positive n score

end R34

end OppermannP2.HalfGreaves.CachedProfile.Family9600
