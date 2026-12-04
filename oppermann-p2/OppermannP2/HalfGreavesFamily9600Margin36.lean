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

namespace R36

abbrev index : Fin 16 := ⟨15, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20341504205 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20341504205 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18941320113 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39282824318 :=
  @joinLow rowCost 1536 0 64 64 20341504205 18941320113 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17558304454 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56841128772 :=
  @joinLow rowCost 1536 0 128 64 39282824318 17558304454 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16558523642 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73399652414 :=
  @joinLow rowCost 1536 0 192 64 56841128772 16558523642 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15211463895 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88611116309 :=
  @joinLow rowCost 1536 0 256 64 73399652414 15211463895 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14076811615 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102687927924 :=
  @joinLow rowCost 1536 0 320 64 88611116309 14076811615 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13307902353 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115995830277 :=
  @joinLow rowCost 1536 0 384 64 102687927924 13307902353 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12445857454 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128441687731 :=
  @joinLow rowCost 1536 0 448 64 115995830277 12445857454 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11735491798 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 140177179529 :=
  @joinLow rowCost 1536 0 512 64 128441687731 11735491798 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11017420912 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 151194600441 :=
  @joinLow rowCost 1536 0 576 64 140177179529 11017420912 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10384564025 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161579164466 :=
  @joinLow rowCost 1536 0 640 64 151194600441 10384564025 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9823736607 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 171402901073 :=
  @joinLow rowCost 1536 0 704 64 161579164466 9823736607 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9324751431 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 180727652504 :=
  @joinLow rowCost 1536 0 768 64 171402901073 9324751431 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8847345343 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 189574997847 :=
  @joinLow rowCost 1536 0 832 64 180727652504 8847345343 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8401439221 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 197976437068 :=
  @joinLow rowCost 1536 0 896 64 189574997847 8401439221 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8012100030 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 205988537098 :=
  @joinLow rowCost 1536 0 960 64 197976437068 8012100030 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7661914801 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 213650451899 :=
  @joinLow rowCost 1536 0 1024 64 205988537098 7661914801 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7325659319 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 220976111218 :=
  @joinLow rowCost 1536 0 1088 64 213650451899 7325659319 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7025861814 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 228001973032 :=
  @joinLow rowCost 1536 0 1152 64 220976111218 7025861814 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6754974897 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 234756947929 :=
  @joinLow rowCost 1536 0 1216 64 228001973032 6754974897 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (0, 0) = (100416779375, 847738939) := by decide +kernel

theorem throughHigh8576 : highAcc rowCost 8576 128 (0,0) = (100416779375, 847738939) :=
  high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (100416779375, 847738939) = (106589277541, 2049280428) := by decide +kernel

theorem throughHigh8448 : highAcc rowCost 8448 256 (0,0) = (106589277541, 2049280428) :=
  @joinHigh rowCost 8448 128 128 (0,0) (100416779375, 847738939) (106589277541, 2049280428) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (106589277541, 2049280428) = (117079269388, 3351129339) := by decide +kernel

theorem throughHigh8320 : highAcc rowCost 8320 384 (0,0) = (117079269388, 3351129339) :=
  @joinHigh rowCost 8320 128 256 (0,0) (106589277541, 2049280428) (117079269388, 3351129339) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (117079269388, 3351129339) = (136760790043, 4835493926) := by decide +kernel

theorem throughHigh8192 : highAcc rowCost 8192 512 (0,0) = (136760790043, 4835493926) :=
  @joinHigh rowCost 8192 128 384 (0,0) (117079269388, 3351129339) (136760790043, 4835493926) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (136760790043, 4835493926) = (146722922313, 6541688989) := by decide +kernel

theorem throughHigh8064 : highAcc rowCost 8064 640 (0,0) = (146722922313, 6541688989) :=
  @joinHigh rowCost 8064 128 512 (0,0) (136760790043, 4835493926) (146722922313, 6541688989) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (146722922313, 6541688989) = (158416643613, 8362644777) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 768 (0,0) = (158416643613, 8362644777) :=
  @joinHigh rowCost 7936 128 640 (0,0) (146722922313, 6541688989) (158416643613, 8362644777) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (158416643613, 8362644777) = (164095010699, 10289519999) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 896 (0,0) = (164095010699, 10289519999) :=
  @joinHigh rowCost 7808 128 768 (0,0) (158416643613, 8362644777) (164095010699, 10289519999) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (164095010699, 10289519999) = (171917270648, 12343233818) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 1024 (0,0) = (171917270648, 12343233818) :=
  @joinHigh rowCost 7680 128 896 (0,0) (164095010699, 10289519999) (171917270648, 12343233818) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (171917270648, 12343233818) = (176406808608, 14482533307) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 1152 (0,0) = (176406808608, 14482533307) :=
  @joinHigh rowCost 7552 128 1024 (0,0) (171917270648, 12343233818) (176406808608, 14482533307) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (176406808608, 14482533307) = (180780832506, 16705773086) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 1280 (0,0) = (180780832506, 16705773086) :=
  @joinHigh rowCost 7424 128 1152 (0,0) (176406808608, 14482533307) (180780832506, 16705773086) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (180780832506, 16705773086) = (186638800684, 19024076902) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 1408 (0,0) = (186638800684, 19024076902) :=
  @joinHigh rowCost 7296 128 1280 (0,0) (180780832506, 16705773086) (186638800684, 19024076902) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (186638800684, 19024076902) = (191795027414, 21441936035) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 1536 (0,0) = (191795027414, 21441936035) :=
  @joinHigh rowCost 7168 128 1408 (0,0) (186638800684, 19024076902) (191795027414, 21441936035) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (191795027414, 21441936035) = (196320933954, 23953366871) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1664 (0,0) = (196320933954, 23953366871) :=
  @joinHigh rowCost 7040 128 1536 (0,0) (191795027414, 21441936035) (196320933954, 23953366871) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (196320933954, 23953366871) = (200690300077, 26556732805) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1792 (0,0) = (200690300077, 26556732805) :=
  @joinHigh rowCost 6912 128 1664 (0,0) (196320933954, 23953366871) (200690300077, 26556732805) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (200690300077, 26556732805) = (204382172312, 29245530072) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1920 (0,0) = (204382172312, 29245530072) :=
  @joinHigh rowCost 6784 128 1792 (0,0) (200690300077, 26556732805) (204382172312, 29245530072) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (204382172312, 29245530072) = (207810380263, 32018808562) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 2048 (0,0) = (207810380263, 32018808562) :=
  @joinHigh rowCost 6656 128 1920 (0,0) (204382172312, 29245530072) (207810380263, 32018808562) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (207810380263, 32018808562) = (210881219120, 34872722476) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 2176 (0,0) = (210881219120, 34872722476) :=
  @joinHigh rowCost 6528 128 2048 (0,0) (207810380263, 32018808562) (210881219120, 34872722476) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (210881219120, 34872722476) = (213679046182, 37806110292) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 2304 (0,0) = (213679046182, 37806110292) :=
  @joinHigh rowCost 6400 128 2176 (0,0) (210881219120, 34872722476) (213679046182, 37806110292) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (213679046182, 37806110292) = (216253493084, 40817646111) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 2432 (0,0) = (216253493084, 40817646111) :=
  @joinHigh rowCost 6272 128 2304 (0,0) (213679046182, 37806110292) (216253493084, 40817646111) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (216253493084, 40817646111) = (218572839047, 43906138562) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 2560 (0,0) = (218572839047, 43906138562) :=
  @joinHigh rowCost 6144 128 2432 (0,0) (216253493084, 40817646111) (218572839047, 43906138562) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (218572839047, 43906138562) = (220716502966, 47070795403) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2688 (0,0) = (220716502966, 47070795403) :=
  @joinHigh rowCost 6016 128 2560 (0,0) (218572839047, 43906138562) (220716502966, 47070795403) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (220716502966, 47070795403) = (222686326348, 50311373630) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2816 (0,0) = (222686326348, 50311373630) :=
  @joinHigh rowCost 5888 128 2688 (0,0) (220716502966, 47070795403) (222686326348, 50311373630) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (222686326348, 50311373630) = (224556210405, 53628189992) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2944 (0,0) = (224556210405, 53628189992) :=
  @joinHigh rowCost 5760 128 2816 (0,0) (222686326348, 50311373630) (224556210405, 53628189992) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (224556210405, 53628189992) = (226316224479, 57021838313) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 3072 (0,0) = (226316224479, 57021838313) :=
  @joinHigh rowCost 5632 128 2944 (0,0) (224556210405, 53628189992) (226316224479, 57021838313) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (226316224479, 57021838313) = (227998503205, 60493518097) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 3200 (0,0) = (227998503205, 60493518097) :=
  @joinHigh rowCost 5504 128 3072 (0,0) (226316224479, 57021838313) (227998503205, 60493518097) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (227998503205, 60493518097) = (229603904071, 64044337514) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 3328 (0,0) = (229603904071, 64044337514) :=
  @joinHigh rowCost 5376 128 3200 (0,0) (227998503205, 60493518097) (229603904071, 64044337514) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (229603904071, 64044337514) = (231138036501, 67675723586) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 3456 (0,0) = (231138036501, 67675723586) :=
  @joinHigh rowCost 5248 128 3328 (0,0) (229603904071, 64044337514) (231138036501, 67675723586) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (231138036501, 67675723586) = (232603194736, 71388997314) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 3584 (0,0) = (232603194736, 71388997314) :=
  @joinHigh rowCost 5120 128 3456 (0,0) (231138036501, 67675723586) (232603194736, 71388997314) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (232603194736, 71388997314) = (234000788666, 75185813247) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3712 (0,0) = (234000788666, 75185813247) :=
  @joinHigh rowCost 4992 128 3584 (0,0) (232603194736, 71388997314) (234000788666, 75185813247) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (234000788666, 75185813247) = (235337101362, 79067845764) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3840 (0,0) = (235337101362, 79067845764) :=
  @joinHigh rowCost 4864 128 3712 (0,0) (234000788666, 75185813247) (235337101362, 79067845764) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (235337101362, 79067845764) = (236669362239, 83037295377) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3968 (0,0) = (236669362239, 83037295377) :=
  @joinHigh rowCost 4736 128 3840 (0,0) (235337101362, 79067845764) (236669362239, 83037295377) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (236669362239, 83037295377) = (238099725362, 87098436699) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 4096 (0,0) = (238099725362, 87098436699) :=
  @joinHigh rowCost 4608 128 3968 (0,0) (236669362239, 83037295377) (238099725362, 87098436699) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (238099725362, 87098436699) = (239504806217, 91254828876) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 4224 (0,0) = (239504806217, 91254828876) :=
  @joinHigh rowCost 4480 128 4096 (0,0) (238099725362, 87098436699) (239504806217, 91254828876) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (239504806217, 91254828876) = (240932278036, 95510223568) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 4352 (0,0) = (240932278036, 95510223568) :=
  @joinHigh rowCost 4352 128 4224 (0,0) (239504806217, 91254828876) (240932278036, 95510223568) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (240932278036, 95510223568) = (242370469712, 99868025528) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 4480 (0,0) = (242370469712, 99868025528) :=
  @joinHigh rowCost 4224 128 4352 (0,0) (240932278036, 95510223568) (242370469712, 99868025528) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (242370469712, 99868025528) = (243773367032, 104331720447) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 4608 (0,0) = (243773367032, 104331720447) :=
  @joinHigh rowCost 4096 128 4480 (0,0) (242370469712, 99868025528) (243773367032, 104331720447) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (243773367032, 104331720447) = (245150155023, 108904911729) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4736 (0,0) = (245150155023, 108904911729) :=
  @joinHigh rowCost 3968 128 4608 (0,0) (243773367032, 104331720447) (245150155023, 108904911729) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (245150155023, 108904911729) = (246522309690, 113591378030) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4864 (0,0) = (246522309690, 113591378030) :=
  @joinHigh rowCost 3840 128 4736 (0,0) (245150155023, 108904911729) (246522309690, 113591378030) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (246522309690, 113591378030) = (247856182207, 118394971573) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4992 (0,0) = (247856182207, 118394971573) :=
  @joinHigh rowCost 3712 128 4864 (0,0) (246522309690, 113591378030) (247856182207, 118394971573) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (247856182207, 118394971573) = (249154666000, 123319753814) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 5120 (0,0) = (249154666000, 123319753814) :=
  @joinHigh rowCost 3584 128 4992 (0,0) (247856182207, 118394971573) (249154666000, 123319753814) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (249154666000, 123319753814) = (250442892068, 128370126785) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 5248 (0,0) = (250442892068, 128370126785) :=
  @joinHigh rowCost 3456 128 5120 (0,0) (249154666000, 123319753814) (250442892068, 128370126785) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (250442892068, 128370126785) = (251688741937, 133550605349) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 5376 (0,0) = (251688741937, 133550605349) :=
  @joinHigh rowCost 3328 128 5248 (0,0) (250442892068, 128370126785) (251688741937, 133550605349) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (251688741937, 133550605349) = (252903201955, 138866090797) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 5504 (0,0) = (252903201955, 138866090797) :=
  @joinHigh rowCost 3200 128 5376 (0,0) (251688741937, 133550605349) (252903201955, 138866090797) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (252903201955, 138866090797) = (254106325480, 144321775442) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 5632 (0,0) = (254106325480, 144321775442) :=
  @joinHigh rowCost 3072 128 5504 (0,0) (252903201955, 138866090797) (254106325480, 144321775442) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (254106325480, 144321775442) = (255261003245, 149923136244) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 5760 (0,0) = (255261003245, 149923136244) :=
  @joinHigh rowCost 2944 128 5632 (0,0) (254106325480, 144321775442) (255261003245, 149923136244) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (255261003245, 149923136244) = (256395024049, 155676188777) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 5888 (0,0) = (256395024049, 155676188777) :=
  @joinHigh rowCost 2816 128 5760 (0,0) (255261003245, 149923136244) (256395024049, 155676188777) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (256395024049, 155676188777) = (257515529700, 161587245313) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 6016 (0,0) = (257515529700, 161587245313) :=
  @joinHigh rowCost 2688 128 5888 (0,0) (256395024049, 155676188777) (257515529700, 161587245313) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (257515529700, 161587245313) = (258583391861, 167663006939) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 6144 (0,0) = (258583391861, 167663006939) :=
  @joinHigh rowCost 2560 128 6016 (0,0) (257515529700, 161587245313) (258583391861, 167663006939) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (258583391861, 167663006939) = (259641151371, 173910924920) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 6272 (0,0) = (259641151371, 173910924920) :=
  @joinHigh rowCost 2432 128 6144 (0,0) (258583391861, 167663006939) (259641151371, 173910924920) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (259641151371, 173910924920) = (260673691066, 180338769844) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 6400 (0,0) = (260673691066, 180338769844) :=
  @joinHigh rowCost 2304 128 6272 (0,0) (259641151371, 173910924920) (260673691066, 180338769844) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (260673691066, 180338769844) = (261670947971, 186955007382) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 6528 (0,0) = (261670947971, 186955007382) :=
  @joinHigh rowCost 2176 128 6400 (0,0) (260673691066, 180338769844) (261670947971, 186955007382) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (261670947971, 186955007382) = (262658552905, 193768862851) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6656 (0,0) = (262658552905, 193768862851) :=
  @joinHigh rowCost 2048 128 6528 (0,0) (261670947971, 186955007382) (262658552905, 193768862851) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (262658552905, 193768862851) = (263609482309, 200790153686) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6784 (0,0) = (263609482309, 200790153686) :=
  @joinHigh rowCost 1920 128 6656 (0,0) (262658552905, 193768862851) (263609482309, 200790153686) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (263609482309, 200790153686) = (264541759753, 208029693074) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6912 (0,0) = (264541759753, 208029693074) :=
  @joinHigh rowCost 1792 128 6784 (0,0) (263609482309, 200790153686) (264541759753, 208029693074) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (264541759753, 208029693074) = (265460382955, 215499120443) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 7040 (0,0) = (265460382955, 215499120443) :=
  @joinHigh rowCost 1664 128 6912 (0,0) (264541759753, 208029693074) (265460382955, 215499120443) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (265460382955, 215499120443) = (266523762498, 223213928829) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 7168 (0,0) = (266523762498, 223213928829) :=
  @joinHigh rowCost 1536 128 7040 (0,0) (265460382955, 215499120443) (266523762498, 223213928829) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (266523762498, 223213928829) = (267775459692, 231194405861) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 7296 (0,0) = (267775459692, 231194405861) :=
  @joinHigh rowCost 1408 128 7168 (0,0) (266523762498, 223213928829) (267775459692, 231194405861) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (267775459692, 231194405861) = (269200149882, 239462402813) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 7424 (0,0) = (269200149882, 239462402813) :=
  @joinHigh rowCost 1280 128 7296 (0,0) (267775459692, 231194405861) (269200149882, 239462402813) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (269200149882, 239462402813) = (270784321210, 248041402656) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 7552 (0,0) = (270784321210, 248041402656) :=
  @joinHigh rowCost 1152 128 7424 (0,0) (269200149882, 239462402813) (270784321210, 248041402656) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (270784321210, 248041402656) = (272515457850, 256956777142) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7680 (0,0) = (272515457850, 256956777142) :=
  @joinHigh rowCost 1024 128 7552 (0,0) (270784321210, 248041402656) (272515457850, 256956777142) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (272515457850, 256956777142) = (274382363146, 266236083580) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7808 (0,0) = (274382363146, 266236083580) :=
  @joinHigh rowCost 896 128 7680 (0,0) (272515457850, 256956777142) (274382363146, 266236083580) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (274382363146, 266236083580) = (276374689633, 275909407419) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7936 (0,0) = (276374689633, 275909407419) :=
  @joinHigh rowCost 768 128 7808 (0,0) (274382363146, 266236083580) (276374689633, 275909407419) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (276374689633, 275909407419) = (278483039386, 286009763444) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 8064 (0,0) = (278483039386, 286009763444) :=
  @joinHigh rowCost 640 128 7936 (0,0) (276374689633, 275909407419) (278483039386, 286009763444) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (278483039386, 286009763444) = (280698810135, 296573570466) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 8192 (0,0) = (280698810135, 296573570466) :=
  @joinHigh rowCost 512 128 8064 (0,0) (278483039386, 286009763444) (280698810135, 296573570466) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (280698810135, 296573570466) = (283014082069, 307641214301) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 8320 (0,0) = (283014082069, 307641214301) :=
  @joinHigh rowCost 384 128 8192 (0,0) (280698810135, 296573570466) (283014082069, 307641214301) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (283014082069, 307641214301) = (285421507844, 319257720950) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 8448 (0,0) = (285421507844, 319257720950) :=
  @joinHigh rowCost 256 128 8320 (0,0) (283014082069, 307641214301) (285421507844, 319257720950) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (285421507844, 319257720950) = (287914195296, 331473567932) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 8576 (0,0) = (287914195296, 331473567932) :=
  @joinHigh rowCost 128 128 8448 (0,0) (285421507844, 319257720950) (287914195296, 331473567932) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (287914195296, 331473567932) = (290485805518, 344345677041) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8704 (0,0) = (290485805518, 344345677041) :=
  @joinHigh rowCost 0 128 8576 (0,0) (287914195296, 331473567932) (290485805518, 344345677041) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465802293 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 579135842673 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 118423140 := by decide +kernel

theorem net_word : ((592465802293*(Y row-256)/Y row:ℕ):ℤ) - 579135842673 -
    squareWords row.lo row.hi row.bits Grid.Q = 45629762 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 312) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^90-1 ≤ n) (upper : n ≤ 2^91-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=90) (upper:=91)
    (by omega : 2^90 ≤ n+1) (by omega : n+1 ≤ 2^91)
  have fit : packetCount (profile4096.row index) ≤ 312 := by decide
  exact @row_from_prefix theta root index 312 checked fit positive n score

end R36

end OppermannP2.HalfGreaves.CachedProfile.Family9600
