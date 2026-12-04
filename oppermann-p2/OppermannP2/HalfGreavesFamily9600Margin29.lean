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

namespace R29

abbrev index : Fin 16 := ⟨8, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20077514153 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20077514153 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18694462482 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38771976635 :=
  @joinLow rowCost 1536 0 64 64 20077514153 18694462482 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17329118843 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56101095478 :=
  @joinLow rowCost 1536 0 128 64 38771976635 17329118843 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16342980793 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72444076271 :=
  @joinLow rowCost 1536 0 192 64 56101095478 16342980793 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15015293899 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87459370170 :=
  @joinLow rowCost 1536 0 256 64 72444076271 15015293899 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13898493223 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101357863393 :=
  @joinLow rowCost 1536 0 320 64 87459370170 13898493223 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13144339874 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114502203267 :=
  @joinLow rowCost 1536 0 384 64 101357863393 13144339874 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12300146711 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 126802349978 :=
  @joinLow rowCost 1536 0 448 64 114502203267 12300146711 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11607784605 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 138410134583 :=
  @joinLow rowCost 1536 0 512 64 126802349978 11607784605 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10909608753 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 149319743336 :=
  @joinLow rowCost 1536 0 576 64 138410134583 10909608753 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10297296426 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 159617039762 :=
  @joinLow rowCost 1536 0 640 64 149319743336 10297296426 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9757724156 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 169374763918 :=
  @joinLow rowCost 1536 0 704 64 159617039762 9757724156 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9280834935 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 178655598853 :=
  @joinLow rowCost 1536 0 768 64 169374763918 9280834935 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8826547722 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 187482146575 :=
  @joinLow rowCost 1536 0 832 64 178655598853 8826547722 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8404571961 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 195886718536 :=
  @joinLow rowCost 1536 0 896 64 187482146575 8404571961 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8039991747 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 203926710283 :=
  @joinLow rowCost 1536 0 960 64 195886718536 8039991747 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7715562882 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 211642273165 :=
  @joinLow rowCost 1536 0 1024 64 203926710283 7715562882 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7405927975 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 219048201140 :=
  @joinLow rowCost 1536 0 1088 64 211642273165 7405927975 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7133798925 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 226182000065 :=
  @joinLow rowCost 1536 0 1152 64 219048201140 7133798925 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6891719750 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 233073719815 :=
  @joinLow rowCost 1536 0 1216 64 226182000065 6891719750 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (0, 0) = (108885664383, 997311347) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 128 (0,0) = (108885664383, 997311347) :=
  high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (108885664383, 997311347) = (115578734683, 2412100451) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 256 (0,0) = (115578734683, 2412100451) :=
  @joinHigh rowCost 7552 128 128 (0,0) (108885664383, 997311347) (115578734683, 2412100451) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (115578734683, 2412100451) = (126953424637, 3946513700) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 384 (0,0) = (126953424637, 3946513700) :=
  @joinHigh rowCost 7424 128 256 (0,0) (115578734683, 2412100451) (126953424637, 3946513700) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (126953424637, 3946513700) = (148294832577, 5697821027) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 512 (0,0) = (148294832577, 5697821027) :=
  @joinHigh rowCost 7296 128 384 (0,0) (126953424637, 3946513700) (148294832577, 5697821027) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (148294832577, 5697821027) = (159097144676, 7712905413) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 640 (0,0) = (159097144676, 7712905413) :=
  @joinHigh rowCost 7168 128 512 (0,0) (148294832577, 5697821027) (159097144676, 7712905413) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (159097144676, 7712905413) = (171777083436, 9865809923) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 768 (0,0) = (171777083436, 9865809923) :=
  @joinHigh rowCost 7040 128 640 (0,0) (159097144676, 7712905413) (171777083436, 9865809923) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (171777083436, 9865809923) = (177934348951, 12146402251) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 896 (0,0) = (177934348951, 12146402251) :=
  @joinHigh rowCost 6912 128 768 (0,0) (171777083436, 9865809923) (177934348951, 12146402251) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (177934348951, 12146402251) = (186416317570, 14579813797) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1024 (0,0) = (186416317570, 14579813797) :=
  @joinHigh rowCost 6784 128 896 (0,0) (177934348951, 12146402251) (186416317570, 14579813797) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (186416317570, 14579813797) = (191284491262, 17117522101) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1152 (0,0) = (191284491262, 17117522101) :=
  @joinHigh rowCost 6656 128 1024 (0,0) (186416317570, 14579813797) (191284491262, 17117522101) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (191284491262, 17117522101) = (196027408742, 19757883173) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1280 (0,0) = (196027408742, 19757883173) :=
  @joinHigh rowCost 6528 128 1152 (0,0) (191284491262, 17117522101) (196027408742, 19757883173) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (196027408742, 19757883173) = (202379422429, 22514450090) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1408 (0,0) = (202379422429, 22514450090) :=
  @joinHigh rowCost 6400 128 1280 (0,0) (196027408742, 19757883173) (202379422429, 22514450090) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (202379422429, 22514450090) = (207970511653, 25392932427) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1536 (0,0) = (207970511653, 25392932427) :=
  @joinHigh rowCost 6272 128 1408 (0,0) (202379422429, 22514450090) (207970511653, 25392932427) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (207970511653, 25392932427) = (212878121155, 28386593669) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1664 (0,0) = (212878121155, 28386593669) :=
  @joinHigh rowCost 6144 128 1536 (0,0) (207970511653, 25392932427) (212878121155, 28386593669) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (212878121155, 28386593669) = (217615988035, 31493876250) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1792 (0,0) = (217615988035, 31493876250) :=
  @joinHigh rowCost 6016 128 1664 (0,0) (212878121155, 28386593669) (217615988035, 31493876250) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (217615988035, 31493876250) = (221619222989, 34707413636) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1920 (0,0) = (221619222989, 34707413636) :=
  @joinHigh rowCost 5888 128 1792 (0,0) (217615988035, 31493876250) (221619222989, 34707413636) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (221619222989, 34707413636) = (225336556912, 38026472374) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2048 (0,0) = (225336556912, 38026472374) :=
  @joinHigh rowCost 5760 128 1920 (0,0) (221619222989, 34707413636) (225336556912, 38026472374) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (225336556912, 38026472374) = (228666382178, 41446862154) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2176 (0,0) = (228666382178, 41446862154) :=
  @joinHigh rowCost 5632 128 2048 (0,0) (225336556912, 38026472374) (228666382178, 41446862154) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (228666382178, 41446862154) = (231700170559, 44967613112) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2304 (0,0) = (231700170559, 44967613112) :=
  @joinHigh rowCost 5504 128 2176 (0,0) (228666382178, 41446862154) (231700170559, 44967613112) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (231700170559, 44967613112) = (234491739489, 48587571550) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2432 (0,0) = (234491739489, 48587571550) :=
  @joinHigh rowCost 5376 128 2304 (0,0) (231700170559, 44967613112) (234491739489, 48587571550) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (234491739489, 48587571550) = (237006692942, 52305758779) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2560 (0,0) = (237006692942, 52305758779) :=
  @joinHigh rowCost 5248 128 2432 (0,0) (234491739489, 48587571550) (237006692942, 52305758779) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (237006692942, 52305758779) = (239331147795, 56121692856) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2688 (0,0) = (239331147795, 56121692856) :=
  @joinHigh rowCost 5120 128 2560 (0,0) (237006692942, 52305758779) (239331147795, 56121692856) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (239331147795, 56121692856) = (241467100859, 60035573255) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2816 (0,0) = (241467100859, 60035573255) :=
  @joinHigh rowCost 4992 128 2688 (0,0) (239331147795, 56121692856) (241467100859, 60035573255) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (241467100859, 60035573255) = (243494685981, 64048299902) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2944 (0,0) = (243494685981, 64048299902) :=
  @joinHigh rowCost 4864 128 2816 (0,0) (241467100859, 60035573255) (243494685981, 64048299902) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (243494685981, 64048299902) = (245403134977, 68161136348) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3072 (0,0) = (245403134977, 68161136348) :=
  @joinHigh rowCost 4736 128 2944 (0,0) (243494685981, 64048299902) (245403134977, 68161136348) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (245403134977, 68161136348) = (247227292632, 72376113324) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3200 (0,0) = (247227292632, 72376113324) :=
  @joinHigh rowCost 4608 128 3072 (0,0) (245403134977, 68161136348) (247227292632, 72376113324) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (247227292632, 72376113324) = (248968088751, 76695188548) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3328 (0,0) = (248968088751, 76695188548) :=
  @joinHigh rowCost 4480 128 3200 (0,0) (247227292632, 72376113324) (248968088751, 76695188548) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (248968088751, 76695188548) = (250631605845, 81120748455) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3456 (0,0) = (250631605845, 81120748455) :=
  @joinHigh rowCost 4352 128 3328 (0,0) (248968088751, 76695188548) (250631605845, 81120748455) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (250631605845, 81120748455) = (252220331641, 85655095470) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3584 (0,0) = (252220331641, 85655095470) :=
  @joinHigh rowCost 4224 128 3456 (0,0) (250631605845, 81120748455) (252220331641, 85655095470) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (252220331641, 85655095470) = (253735794939, 90300987945) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3712 (0,0) = (253735794939, 90300987945) :=
  @joinHigh rowCost 4096 128 3584 (0,0) (252220331641, 85655095470) (253735794939, 90300987945) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (253735794939, 90300987945) = (255184808706, 95061262689) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3840 (0,0) = (255184808706, 95061262689) :=
  @joinHigh rowCost 3968 128 3712 (0,0) (253735794939, 90300987945) (255184808706, 95061262689) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (255184808706, 95061262689) = (256629428933, 99939461740) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3968 (0,0) = (256629428933, 99939461740) :=
  @joinHigh rowCost 3840 128 3840 (0,0) (255184808706, 95061262689) (256629428933, 99939461740) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (256629428933, 99939461740) = (258180425092, 104941749194) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4096 (0,0) = (258180425092, 104941749194) :=
  @joinHigh rowCost 3712 128 3968 (0,0) (256629428933, 99939461740) (258180425092, 104941749194) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (258180425092, 104941749194) = (259704006741, 110073496081) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4224 (0,0) = (259704006741, 110073496081) :=
  @joinHigh rowCost 3584 128 4096 (0,0) (258180425092, 104941749194) (259704006741, 110073496081) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (259704006741, 110073496081) = (261251867750, 115340403645) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4352 (0,0) = (261251867750, 115340403645) :=
  @joinHigh rowCost 3456 128 4224 (0,0) (259704006741, 110073496081) (261251867750, 115340403645) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (261251867750, 115340403645) = (262811352700, 120747843755) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4480 (0,0) = (262811352700, 120747843755) :=
  @joinHigh rowCost 3328 128 4352 (0,0) (261251867750, 115340403645) (262811352700, 120747843755) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (262811352700, 120747843755) = (264332566661, 126301395070) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4608 (0,0) = (264332566661, 126301395070) :=
  @joinHigh rowCost 3200 128 4480 (0,0) (262811352700, 120747843755) (264332566661, 126301395070) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (264332566661, 126301395070) = (265825469302, 132006899133) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4736 (0,0) = (265825469302, 132006899133) :=
  @joinHigh rowCost 3072 128 4608 (0,0) (264332566661, 126301395070) (265825469302, 132006899133) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (265825469302, 132006899133) = (267313347857, 137870544456) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4864 (0,0) = (267313347857, 137870544456) :=
  @joinHigh rowCost 2944 128 4736 (0,0) (265825469302, 132006899133) (267313347857, 137870544456) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (267313347857, 137870544456) = (268759715646, 143898752873) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4992 (0,0) = (268759715646, 143898752873) :=
  @joinHigh rowCost 2816 128 4864 (0,0) (267313347857, 137870544456) (268759715646, 143898752873) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (268759715646, 143898752873) = (270167710120, 150098364422) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 5120 (0,0) = (270167710120, 150098364422) :=
  @joinHigh rowCost 2688 128 4992 (0,0) (268759715646, 143898752873) (270167710120, 150098364422) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (270167710120, 150098364422) = (271564581760, 156476821316) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 5248 (0,0) = (271564581760, 156476821316) :=
  @joinHigh rowCost 2560 128 5120 (0,0) (270167710120, 150098364422) (271564581760, 156476821316) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (271564581760, 156476821316) = (272915503305, 163041901809) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 5376 (0,0) = (272915503305, 163041901809) :=
  @joinHigh rowCost 2432 128 5248 (0,0) (271564581760, 156476821316) (272915503305, 163041901809) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (272915503305, 163041901809) = (274232387662, 169802089133) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 5504 (0,0) = (274232387662, 169802089133) :=
  @joinHigh rowCost 2304 128 5376 (0,0) (272915503305, 163041901809) (274232387662, 169802089133) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (274232387662, 169802089133) = (275536979436, 176766478861) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 5632 (0,0) = (275536979436, 176766478861) :=
  @joinHigh rowCost 2176 128 5504 (0,0) (274232387662, 169802089133) (275536979436, 176766478861) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (275536979436, 176766478861) = (276789039663, 183944801350) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 5760 (0,0) = (276789039663, 183944801350) :=
  @joinHigh rowCost 2048 128 5632 (0,0) (275536979436, 176766478861) (276789039663, 183944801350) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (276789039663, 183944801350) = (278018700776, 191347783580) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 5888 (0,0) = (278018700776, 191347783580) :=
  @joinHigh rowCost 1920 128 5760 (0,0) (276789039663, 183944801350) (278018700776, 191347783580) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (278018700776, 191347783580) = (279233706903, 198986881770) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6016 (0,0) = (279233706903, 198986881770) :=
  @joinHigh rowCost 1792 128 5888 (0,0) (278018700776, 191347783580) (279233706903, 198986881770) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (279233706903, 198986881770) = (280391629729, 206874446432) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6144 (0,0) = (280391629729, 206874446432) :=
  @joinHigh rowCost 1664 128 6016 (0,0) (279233706903, 198986881770) (280391629729, 206874446432) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (280391629729, 206874446432) = (281538597872, 215024249159) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6272 (0,0) = (281538597872, 215024249159) :=
  @joinHigh rowCost 1536 128 6144 (0,0) (280391629729, 206874446432) (281538597872, 215024249159) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (281538597872, 215024249159) = (282658219228, 223450990364) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6400 (0,0) = (282658219228, 223450990364) :=
  @joinHigh rowCost 1408 128 6272 (0,0) (281538597872, 215024249159) (282658219228, 223450990364) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (282658219228, 223450990364) = (283739582137, 232170865635) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6528 (0,0) = (283739582137, 232170865635) :=
  @joinHigh rowCost 1280 128 6400 (0,0) (282658219228, 223450990364) (283739582137, 232170865635) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (283739582137, 232170865635) = (284810479053, 241201746124) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6656 (0,0) = (284810479053, 241201746124) :=
  @joinHigh rowCost 1152 128 6528 (0,0) (283739582137, 232170865635) (284810479053, 241201746124) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (284810479053, 241201746124) = (285841607322, 250563066719) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6784 (0,0) = (285841607322, 250563066719) :=
  @joinHigh rowCost 1024 128 6656 (0,0) (284810479053, 241201746124) (285841607322, 250563066719) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (285841607322, 250563066719) = (286852510576, 260276492669) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6912 (0,0) = (286852510576, 260276492669) :=
  @joinHigh rowCost 896 128 6784 (0,0) (285841607322, 250563066719) (286852510576, 260276492669) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (286852510576, 260276492669) = (287848608024, 270365852546) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7040 (0,0) = (287848608024, 270365852546) :=
  @joinHigh rowCost 768 128 6912 (0,0) (286852510576, 260276492669) (287848608024, 270365852546) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (287848608024, 270365852546) = (289001670179, 280861445110) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7168 (0,0) = (289001670179, 280861445110) :=
  @joinHigh rowCost 640 128 7040 (0,0) (287848608024, 270365852546) (289001670179, 280861445110) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (289001670179, 280861445110) = (290358932196, 291801667612) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7296 (0,0) = (290358932196, 291801667612) :=
  @joinHigh rowCost 512 128 7168 (0,0) (289001670179, 280861445110) (290358932196, 291801667612) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (290358932196, 291801667612) = (291903776981, 303229008559) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7424 (0,0) = (291903776981, 303229008559) :=
  @joinHigh rowCost 384 128 7296 (0,0) (290358932196, 291801667612) (291903776981, 303229008559) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (291903776981, 303229008559) = (293621553119, 315190534820) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7552 (0,0) = (293621553119, 315190534820) :=
  @joinHigh rowCost 256 128 7424 (0,0) (291903776981, 303229008559) (293621553119, 315190534820) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (293621553119, 315190534820) = (295498689235, 327738732022) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7680 (0,0) = (295498689235, 327738732022) :=
  @joinHigh rowCost 128 128 7552 (0,0) (293621553119, 315190534820) (295498689235, 327738732022) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (295498689235, 327738732022) = (297523044375, 340932526442) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7808 (0,0) = (297523044375, 340932526442) :=
  @joinHigh rowCost 0 128 7680 (0,0) (295498689235, 327738732022) (297523044375, 340932526442) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465247812 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 574040268684 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 128792795 := by decide +kernel

theorem net_word : ((592465247812*(Y row-256)/Y row:ℕ):ℤ) - 574040268684 -
    squareWords row.lo row.hi row.bits Grid.Q = 4019915301 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 284) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^83-1 ≤ n) (upper : n ≤ 2^84-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=83) (upper:=84)
    (by omega : 2^83 ≤ n+1) (by omega : n+1 ≤ 2^84)
  have fit : packetCount (profile4096.row index) ≤ 284 := by decide
  exact @row_from_prefix theta root index 284 checked fit positive n score

end R29

end OppermannP2.HalfGreaves.CachedProfile.Family9600
