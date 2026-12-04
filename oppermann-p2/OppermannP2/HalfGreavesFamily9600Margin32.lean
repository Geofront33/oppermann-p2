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

namespace R32

abbrev index : Fin 16 := ⟨11, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20195808362 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20195808362 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18804976631 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39000784993 :=
  @joinLow rowCost 1536 0 64 64 20195808362 18804976631 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17431556389 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56432341382 :=
  @joinLow rowCost 1536 0 128 64 39000784993 17431556389 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16439067482 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72871408864 :=
  @joinLow rowCost 1536 0 192 64 56432341382 16439067482 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15102381757 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87973790621 :=
  @joinLow rowCost 1536 0 256 64 72871408864 15102381757 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13977157660 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101950948281 :=
  @joinLow rowCost 1536 0 320 64 87973790621 13977157660 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13215804050 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115166752331 :=
  @joinLow rowCost 1536 0 384 64 101950948281 13215804050 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12362898895 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127529651226 :=
  @joinLow rowCost 1536 0 448 64 115166752331 12362898895 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11661689333 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139191340559 :=
  @joinLow rowCost 1536 0 512 64 127529651226 11661689333 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10953838545 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150145179104 :=
  @joinLow rowCost 1536 0 576 64 139191340559 10953838545 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10331559594 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 160476738698 :=
  @joinLow rowCost 1536 0 640 64 150145179104 10331559594 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9781687378 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 170258426076 :=
  @joinLow rowCost 1536 0 704 64 160476738698 9781687378 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9294092001 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 179552518077 :=
  @joinLow rowCost 1536 0 768 64 170258426076 9294092001 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8828621000 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 188381139077 :=
  @joinLow rowCost 1536 0 832 64 179552518077 8828621000 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8395070526 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 196776209603 :=
  @joinLow rowCost 1536 0 896 64 188381139077 8395070526 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8018492676 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 204794702279 :=
  @joinLow rowCost 1536 0 960 64 196776209603 8018492676 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7681573151 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 212476275430 :=
  @joinLow rowCost 1536 0 1024 64 204794702279 7681573151 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7359037593 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 219835313023 :=
  @joinLow rowCost 1536 0 1088 64 212476275430 7359037593 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7073477289 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 226908790312 :=
  @joinLow rowCost 1536 0 1152 64 219835313023 7073477289 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6817395459 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 233726185771 :=
  @joinLow rowCost 1536 0 1216 64 226908790312 6817395459 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (0, 0) = (105087327253, 928715025) := by decide +kernel

theorem throughHigh8064 : highAcc rowCost 8064 128 (0,0) = (105087327253, 928715025) :=
  high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (105087327253, 928715025) = (111546918357, 2245670093) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 256 (0,0) = (111546918357, 2245670093) :=
  @joinHigh rowCost 7936 128 128 (0,0) (105087327253, 928715025) (111546918357, 2245670093) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (111546918357, 2245670093) = (122524816801, 3673344120) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 384 (0,0) = (122524816801, 3673344120) :=
  @joinHigh rowCost 7808 128 256 (0,0) (111546918357, 2245670093) (122524816801, 3673344120) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (122524816801, 3673344120) = (143121757022, 5302082791) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 512 (0,0) = (143121757022, 5302082791) :=
  @joinHigh rowCost 7680 128 384 (0,0) (122524816801, 3673344120) (143121757022, 5302082791) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (143121757022, 5302082791) = (153547244281, 7175278965) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 640 (0,0) = (153547244281, 7175278965) :=
  @joinHigh rowCost 7552 128 512 (0,0) (143121757022, 5302082791) (153547244281, 7175278965) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (153547244281, 7175278965) = (165784859595, 9175636135) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 768 (0,0) = (165784859595, 9175636135) :=
  @joinHigh rowCost 7424 128 640 (0,0) (153547244281, 7175278965) (165784859595, 9175636135) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (165784859595, 9175636135) = (171727336778, 11293604748) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 896 (0,0) = (171727336778, 11293604748) :=
  @joinHigh rowCost 7296 128 768 (0,0) (165784859595, 9175636135) (171727336778, 11293604748) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (171727336778, 11293604748) = (179913422771, 13552367332) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 1024 (0,0) = (179913422771, 13552367332) :=
  @joinHigh rowCost 7168 128 896 (0,0) (171727336778, 11293604748) (179913422771, 13552367332) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (179913422771, 13552367332) = (184611776450, 15906733100) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1152 (0,0) = (184611776450, 15906733100) :=
  @joinHigh rowCost 7040 128 1024 (0,0) (179913422771, 13552367332) (184611776450, 15906733100) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (184611776450, 15906733100) = (189189243321, 18355046581) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1280 (0,0) = (189189243321, 18355046581) :=
  @joinHigh rowCost 6912 128 1152 (0,0) (184611776450, 15906733100) (189189243321, 18355046581) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (189189243321, 18355046581) = (195319675135, 20909730201) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1408 (0,0) = (195319675135, 20909730201) :=
  @joinHigh rowCost 6784 128 1280 (0,0) (189189243321, 18355046581) (195319675135, 20909730201) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (195319675135, 20909730201) = (200715726363, 23575919092) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1536 (0,0) = (200715726363, 23575919092) :=
  @joinHigh rowCost 6656 128 1408 (0,0) (195319675135, 20909730201) (200715726363, 23575919092) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (200715726363, 23575919092) = (205452140184, 26347209614) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1664 (0,0) = (205452140184, 26347209614) :=
  @joinHigh rowCost 6528 128 1536 (0,0) (200715726363, 23575919092) (205452140184, 26347209614) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (205452140184, 26347209614) = (210024732639, 29221993125) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1792 (0,0) = (210024732639, 29221993125) :=
  @joinHigh rowCost 6400 128 1664 (0,0) (205452140184, 26347209614) (210024732639, 29221993125) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (210024732639, 29221993125) = (213888319861, 32193286085) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1920 (0,0) = (213888319861, 32193286085) :=
  @joinHigh rowCost 6272 128 1792 (0,0) (210024732639, 29221993125) (213888319861, 32193286085) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (213888319861, 32193286085) = (217475979345, 35260239384) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 2048 (0,0) = (217475979345, 35260239384) :=
  @joinHigh rowCost 6144 128 1920 (0,0) (213888319861, 32193286085) (217475979345, 35260239384) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (217475979345, 35260239384) = (220689647916, 38418805474) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2176 (0,0) = (220689647916, 38418805474) :=
  @joinHigh rowCost 6016 128 2048 (0,0) (217475979345, 35260239384) (220689647916, 38418805474) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (220689647916, 38418805474) = (223617606469, 41667908820) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2304 (0,0) = (223617606469, 41667908820) :=
  @joinHigh rowCost 5888 128 2176 (0,0) (220689647916, 38418805474) (223617606469, 41667908820) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (223617606469, 41667908820) = (226311795088, 45006297999) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2432 (0,0) = (226311795088, 45006297999) :=
  @joinHigh rowCost 5760 128 2304 (0,0) (223617606469, 41667908820) (226311795088, 45006297999) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (226311795088, 45006297999) = (228739017607, 48432876832) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2560 (0,0) = (228739017607, 48432876832) :=
  @joinHigh rowCost 5632 128 2432 (0,0) (226311795088, 45006297999) (228739017607, 48432876832) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (228739017607, 48432876832) = (230982386825, 51946999437) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2688 (0,0) = (230982386825, 51946999437) :=
  @joinHigh rowCost 5504 128 2560 (0,0) (228739017607, 48432876832) (230982386825, 51946999437) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (230982386825, 51946999437) = (233043829899, 55548638723) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2816 (0,0) = (233043829899, 55548638723) :=
  @joinHigh rowCost 5376 128 2688 (0,0) (230982386825, 51946999437) (233043829899, 55548638723) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (233043829899, 55548638723) = (235000685307, 59238401203) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2944 (0,0) = (235000685307, 59238401203) :=
  @joinHigh rowCost 5248 128 2816 (0,0) (233043829899, 55548638723) (235000685307, 59238401203) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (235000685307, 59238401203) = (236842560501, 63017214976) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 3072 (0,0) = (236842560501, 63017214976) :=
  @joinHigh rowCost 5120 128 2944 (0,0) (235000685307, 59238401203) (236842560501, 63017214976) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (236842560501, 63017214976) = (238603084749, 66886698205) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3200 (0,0) = (238603084749, 66886698205) :=
  @joinHigh rowCost 4992 128 3072 (0,0) (236842560501, 63017214976) (238603084749, 66886698205) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (238603084749, 66886698205) = (240283155423, 70848385142) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3328 (0,0) = (240283155423, 70848385142) :=
  @joinHigh rowCost 4864 128 3200 (0,0) (238603084749, 66886698205) (240283155423, 70848385142) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (240283155423, 70848385142) = (241888642850, 74904185040) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3456 (0,0) = (241888642850, 74904185040) :=
  @joinHigh rowCost 4736 128 3328 (0,0) (240283155423, 70848385142) (241888642850, 74904185040) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (241888642850, 74904185040) = (243421947979, 79055909979) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3584 (0,0) = (243421947979, 79055909979) :=
  @joinHigh rowCost 4608 128 3456 (0,0) (241888642850, 74904185040) (243421947979, 79055909979) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (243421947979, 79055909979) = (244884546278, 83305767759) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3712 (0,0) = (244884546278, 83305767759) :=
  @joinHigh rowCost 4480 128 3584 (0,0) (243421947979, 79055909979) (244884546278, 83305767759) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (244884546278, 83305767759) = (246283013053, 87656013728) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3840 (0,0) = (246283013053, 87656013728) :=
  @joinHigh rowCost 4352 128 3712 (0,0) (244884546278, 83305767759) (246283013053, 87656013728) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (246283013053, 87656013728) = (247677239552, 92109520843) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3968 (0,0) = (247677239552, 92109520843) :=
  @joinHigh rowCost 4224 128 3840 (0,0) (246283013053, 87656013728) (247677239552, 92109520843) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (247677239552, 92109520843) = (249174131193, 96671523343) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 4096 (0,0) = (249174131193, 96671523343) :=
  @joinHigh rowCost 4096 128 3968 (0,0) (247677239552, 92109520843) (249174131193, 96671523343) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (249174131193, 96671523343) = (250644564645, 101346493124) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4224 (0,0) = (250644564645, 101346493124) :=
  @joinHigh rowCost 3968 128 4096 (0,0) (249174131193, 96671523343) (250644564645, 101346493124) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (250644564645, 101346493124) = (252138430503, 106139161755) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4352 (0,0) = (252138430503, 106139161755) :=
  @joinHigh rowCost 3840 128 4224 (0,0) (250644564645, 101346493124) (252138430503, 106139161755) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (252138430503, 106139161755) = (253643514815, 111053916510) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4480 (0,0) = (253643514815, 111053916510) :=
  @joinHigh rowCost 3712 128 4352 (0,0) (252138430503, 106139161755) (253643514815, 111053916510) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (253643514815, 111053916510) = (255111663173, 116095285027) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4608 (0,0) = (255111663173, 116095285027) :=
  @joinHigh rowCost 3584 128 4480 (0,0) (253643514815, 111053916510) (255111663173, 116095285027) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (255111663173, 116095285027) = (256552487814, 121267981392) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4736 (0,0) = (256552487814, 121267981392) :=
  @joinHigh rowCost 3456 128 4608 (0,0) (255111663173, 116095285027) (256552487814, 121267981392) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (256552487814, 121267981392) = (257988463629, 126576976632) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4864 (0,0) = (257988463629, 126576976632) :=
  @joinHigh rowCost 3328 128 4736 (0,0) (256552487814, 121267981392) (257988463629, 126576976632) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (257988463629, 126576976632) = (259384376728, 132027389458) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4992 (0,0) = (259384376728, 132027389458) :=
  @joinHigh rowCost 3200 128 4864 (0,0) (257988463629, 126576976632) (259384376728, 132027389458) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (259384376728, 132027389458) = (260743255116, 137624646546) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 5120 (0,0) = (260743255116, 137624646546) :=
  @joinHigh rowCost 3072 128 4992 (0,0) (259384376728, 132027389458) (260743255116, 137624646546) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (260743255116, 137624646546) = (262091398676, 143374639906) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 5248 (0,0) = (262091398676, 143374639906) :=
  @joinHigh rowCost 2944 128 5120 (0,0) (260743255116, 137624646546) (262091398676, 143374639906) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (262091398676, 143374639906) = (263395195050, 149283476960) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 5376 (0,0) = (263395195050, 149283476960) :=
  @joinHigh rowCost 2816 128 5248 (0,0) (262091398676, 143374639906) (263395195050, 149283476960) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (263395195050, 149283476960) = (264666141581, 155357802059) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 5504 (0,0) = (264666141581, 155357802059) :=
  @joinHigh rowCost 2688 128 5376 (0,0) (263395195050, 149283476960) (264666141581, 155357802059) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (264666141581, 155357802059) = (265925224339, 161604699793) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 5632 (0,0) = (265925224339, 161604699793) :=
  @joinHigh rowCost 2560 128 5504 (0,0) (264666141581, 155357802059) (265925224339, 161604699793) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (265925224339, 161604699793) = (267133608047, 168031700689) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 5760 (0,0) = (267133608047, 168031700689) :=
  @joinHigh rowCost 2432 128 5632 (0,0) (265925224339, 161604699793) (267133608047, 168031700689) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (267133608047, 168031700689) = (268320374005, 174647087958) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 5888 (0,0) = (268320374005, 174647087958) :=
  @joinHigh rowCost 2304 128 5760 (0,0) (267133608047, 168031700689) (268320374005, 174647087958) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (268320374005, 174647087958) = (269492996197, 181459637845) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 6016 (0,0) = (269492996197, 181459637845) :=
  @joinHigh rowCost 2176 128 5888 (0,0) (268320374005, 174647087958) (269492996197, 181459637845) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (269492996197, 181459637845) = (270610526366, 188478744797) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6144 (0,0) = (270610526366, 188478744797) :=
  @joinHigh rowCost 2048 128 6016 (0,0) (269492996197, 181459637845) (270610526366, 188478744797) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (270610526366, 188478744797) = (271717483993, 195714862825) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6272 (0,0) = (271717483993, 195714862825) :=
  @joinHigh rowCost 1920 128 6144 (0,0) (270610526366, 188478744797) (271717483993, 195714862825) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (271717483993, 195714862825) = (272798048790, 203179035251) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6400 (0,0) = (272798048790, 203179035251) :=
  @joinHigh rowCost 1792 128 6272 (0,0) (271717483993, 195714862825) (272798048790, 203179035251) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (272798048790, 203179035251) = (273841689737, 210883360763) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6528 (0,0) = (273841689737, 210883360763) :=
  @joinHigh rowCost 1664 128 6400 (0,0) (272798048790, 203179035251) (273841689737, 210883360763) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (273841689737, 210883360763) = (274875229784, 218841107116) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6656 (0,0) = (274875229784, 218841107116) :=
  @joinHigh rowCost 1536 128 6528 (0,0) (273841689737, 210883360763) (274875229784, 218841107116) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (274875229784, 218841107116) = (275870388462, 227066559456) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6784 (0,0) = (275870388462, 227066559456) :=
  @joinHigh rowCost 1408 128 6656 (0,0) (274875229784, 218841107116) (275870388462, 227066559456) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (275870388462, 227066559456) = (276846027649, 235575543730) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6912 (0,0) = (276846027649, 235575543730) :=
  @joinHigh rowCost 1280 128 6784 (0,0) (275870388462, 227066559456) (276846027649, 235575543730) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (276846027649, 235575543730) = (277807377511, 244385290253) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 7040 (0,0) = (277807377511, 244385290253) :=
  @joinHigh rowCost 1152 128 6912 (0,0) (276846027649, 235575543730) (277807377511, 244385290253) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (277807377511, 244385290253) = (278920216568, 253518090046) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7168 (0,0) = (278920216568, 253518090046) :=
  @joinHigh rowCost 1024 128 7040 (0,0) (277807377511, 244385290253) (278920216568, 253518090046) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (278920216568, 253518090046) = (280230132235, 263002549114) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7296 (0,0) = (280230132235, 263002549114) :=
  @joinHigh rowCost 896 128 7168 (0,0) (278920216568, 253518090046) (280230132235, 263002549114) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (280230132235, 263002549114) = (281721087086, 272869916108) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7424 (0,0) = (281721087086, 272869916108) :=
  @joinHigh rowCost 768 128 7296 (0,0) (280230132235, 263002549114) (281721087086, 272869916108) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (281721087086, 272869916108) = (283378940801, 283154310705) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7552 (0,0) = (283378940801, 283154310705) :=
  @joinHigh rowCost 640 128 7424 (0,0) (281721087086, 272869916108) (283378940801, 283154310705) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (283378940801, 283154310705) = (285190595425, 293893209026) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7680 (0,0) = (285190595425, 293893209026) :=
  @joinHigh rowCost 512 128 7552 (0,0) (283378940801, 283154310705) (285190595425, 293893209026) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (285190595425, 293893209026) = (287144333525, 305128019596) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7808 (0,0) = (287144333525, 305128019596) :=
  @joinHigh rowCost 384 128 7680 (0,0) (285190595425, 293893209026) (287144333525, 305128019596) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (287144333525, 305128019596) = (289229326360, 316904769306) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7936 (0,0) = (289229326360, 316904769306) :=
  @joinHigh rowCost 256 128 7808 (0,0) (287144333525, 305128019596) (289229326360, 316904769306) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (289229326360, 316904769306) = (291435738892, 329274930836) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 8064 (0,0) = (291435738892, 329274930836) :=
  @joinHigh rowCost 128 128 7936 (0,0) (289229326360, 316904769306) (291435738892, 329274930836) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (291435738892, 329274930836) = (293754568746, 342296431504) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8192 (0,0) = (293754568746, 342296431504) :=
  @joinHigh rowCost 0 128 8064 (0,0) (291435738892, 329274930836) (293754568746, 342296431504) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465611674 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 576056208768 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 124056168 := by decide +kernel

theorem net_word : ((592465611674*(Y row-256)/Y row:ℕ):ℤ) - 576056208768 -
    squareWords row.lo row.hi row.bits Grid.Q = 2507076699 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 296) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^86-1 ≤ n) (upper : n ≤ 2^87-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=86) (upper:=87)
    (by omega : 2^86 ≤ n+1) (by omega : n+1 ≤ 2^87)
  have fit : packetCount (profile4096.row index) ≤ 296 := by decide
  exact @row_from_prefix theta root index 296 checked fit positive n score

end R32

end OppermannP2.HalfGreaves.CachedProfile.Family9600
