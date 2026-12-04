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

namespace R25

abbrev index : Fin 16 := ⟨4, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19906431508 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19906431508 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18535151370 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38441582878 :=
  @joinLow rowCost 1536 0 64 64 19906431508 18535151370 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17182240132 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55623823010 :=
  @joinLow rowCost 1536 0 128 64 38441582878 17182240132 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16206372424 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 71830195434 :=
  @joinLow rowCost 1536 0 192 64 55623823010 16206372424 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14893106086 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86723301520 :=
  @joinLow rowCost 1536 0 256 64 71830195434 14893106086 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13790317632 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100513619152 :=
  @joinLow rowCost 1536 0 320 64 86723301520 13790317632 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13048885649 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 113562504801 :=
  @joinLow rowCost 1536 0 384 64 100513619152 13048885649 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12219625412 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 125782130213 :=
  @joinLow rowCost 1536 0 448 64 113562504801 12219625412 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11542450527 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 137324580740 :=
  @joinLow rowCost 1536 0 512 64 125782130213 11542450527 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10860607248 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 148185187988 :=
  @joinLow rowCost 1536 0 576 64 137324580740 10860607248 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10265123277 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 158450311265 :=
  @joinLow rowCost 1536 0 640 64 148185187988 10265123277 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9742985965 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 168193297230 :=
  @joinLow rowCost 1536 0 704 64 158450311265 9742985965 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9284257026 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 177477554256 :=
  @joinLow rowCost 1536 0 768 64 168193297230 9284257026 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8848859586 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 186326413842 :=
  @joinLow rowCost 1536 0 832 64 177477554256 8848859586 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8446395105 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 194772808947 :=
  @joinLow rowCost 1536 0 896 64 186326413842 8446395105 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8102111568 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 202874920515 :=
  @joinLow rowCost 1536 0 960 64 194772808947 8102111568 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7798861904 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 210673782419 :=
  @joinLow rowCost 1536 0 1024 64 202874920515 7798861904 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7511075757 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 218184858176 :=
  @joinLow rowCost 1536 0 1088 64 210673782419 7511075757 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7261761043 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225446619219 :=
  @joinLow rowCost 1536 0 1152 64 218184858176 7261761043 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7043540622 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232490159841 :=
  @joinLow rowCost 1536 0 1216 64 225446619219 7043540622 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (0, 0) = (114398862580, 1101257731) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 128 (0,0) = (114398862580, 1101257731) :=
  high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (114398862580, 1101257731) = (121430822515, 2664407227) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 256 (0,0) = (121430822515, 2664407227) :=
  @joinHigh rowCost 7040 128 128 (0,0) (114398862580, 1101257731) (121430822515, 2664407227) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (121430822515, 2664407227) = (133381446138, 4360818687) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 384 (0,0) = (133381446138, 4360818687) :=
  @joinHigh rowCost 6912 128 256 (0,0) (121430822515, 2664407227) (133381446138, 4360818687) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (133381446138, 4360818687) = (155803431694, 6298306913) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 512 (0,0) = (155803431694, 6298306913) :=
  @joinHigh rowCost 6784 128 384 (0,0) (133381446138, 4360818687) (155803431694, 6298306913) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (155803431694, 6298306913) = (167152696305, 8529104058) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 640 (0,0) = (167152696305, 8529104058) :=
  @joinHigh rowCost 6656 128 512 (0,0) (155803431694, 6298306913) (167152696305, 8529104058) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (167152696305, 8529104058) = (180474657280, 10914135348) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 768 (0,0) = (180474657280, 10914135348) :=
  @joinHigh rowCost 6528 128 640 (0,0) (167152696305, 8529104058) (180474657280, 10914135348) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (180474657280, 10914135348) = (186943683075, 13442415366) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 896 (0,0) = (186943683075, 13442415366) :=
  @joinHigh rowCost 6400 128 768 (0,0) (180474657280, 10914135348) (186943683075, 13442415366) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (186943683075, 13442415366) = (195855118460, 16142083067) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1024 (0,0) = (195855118460, 16142083067) :=
  @joinHigh rowCost 6272 128 896 (0,0) (186943683075, 13442415366) (195855118460, 16142083067) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (195855118460, 16142083067) = (200969781959, 18959575705) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1152 (0,0) = (200969781959, 18959575705) :=
  @joinHigh rowCost 6144 128 1024 (0,0) (195855118460, 16142083067) (200969781959, 18959575705) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (200969781959, 18959575705) = (205952847159, 21893302044) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1280 (0,0) = (205952847159, 21893302044) :=
  @joinHigh rowCost 6016 128 1152 (0,0) (200969781959, 18959575705) (205952847159, 21893302044) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (205952847159, 21893302044) = (212626481792, 24958581818) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1408 (0,0) = (212626481792, 24958581818) :=
  @joinHigh rowCost 5888 128 1280 (0,0) (205952847159, 21893302044) (212626481792, 24958581818) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (212626481792, 24958581818) = (218500664142, 28162046348) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1536 (0,0) = (218500664142, 28162046348) :=
  @joinHigh rowCost 5760 128 1408 (0,0) (212626481792, 24958581818) (218500664142, 28162046348) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (218500664142, 28162046348) = (223656760200, 31496495842) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1664 (0,0) = (223656760200, 31496495842) :=
  @joinHigh rowCost 5632 128 1536 (0,0) (218500664142, 28162046348) (223656760200, 31496495842) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (223656760200, 31496495842) = (228634519075, 34960499332) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1792 (0,0) = (228634519075, 34960499332) :=
  @joinHigh rowCost 5504 128 1664 (0,0) (223656760200, 31496495842) (228634519075, 34960499332) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (228634519075, 34960499332) = (232840449469, 38546152672) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1920 (0,0) = (232840449469, 38546152672) :=
  @joinHigh rowCost 5376 128 1792 (0,0) (228634519075, 34960499332) (232840449469, 38546152672) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (232840449469, 38546152672) = (236746002832, 42252952284) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2048 (0,0) = (236746002832, 42252952284) :=
  @joinHigh rowCost 5248 128 1920 (0,0) (232840449469, 38546152672) (236746002832, 42252952284) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (236746002832, 42252952284) = (240244426845, 46076543158) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2176 (0,0) = (240244426845, 46076543158) :=
  @joinHigh rowCost 5120 128 2048 (0,0) (236746002832, 42252952284) (240244426845, 46076543158) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (240244426845, 46076543158) = (243431824764, 50016175964) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2304 (0,0) = (243431824764, 50016175964) :=
  @joinHigh rowCost 4992 128 2176 (0,0) (240244426845, 46076543158) (243431824764, 50016175964) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (243431824764, 50016175964) = (246364738957, 54070909013) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2432 (0,0) = (246364738957, 54070909013) :=
  @joinHigh rowCost 4864 128 2304 (0,0) (243431824764, 50016175964) (246364738957, 54070909013) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (246364738957, 54070909013) = (249007031825, 58240010188) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2560 (0,0) = (249007031825, 58240010188) :=
  @joinHigh rowCost 4736 128 2432 (0,0) (246364738957, 54070909013) (249007031825, 58240010188) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (249007031825, 58240010188) = (251449180595, 62523320522) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2688 (0,0) = (251449180595, 62523320522) :=
  @joinHigh rowCost 4608 128 2560 (0,0) (249007031825, 58240010188) (251449180595, 62523320522) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (251449180595, 62523320522) = (253693283181, 66921464626) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2816 (0,0) = (253693283181, 66921464626) :=
  @joinHigh rowCost 4480 128 2688 (0,0) (251449180595, 62523320522) (253693283181, 66921464626) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (253693283181, 66921464626) = (255823530841, 71435877408) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2944 (0,0) = (255823530841, 71435877408) :=
  @joinHigh rowCost 4352 128 2816 (0,0) (253693283181, 66921464626) (255823530841, 71435877408) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (255823530841, 71435877408) = (257828610165, 76068429637) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3072 (0,0) = (257828610165, 76068429637) :=
  @joinHigh rowCost 4224 128 2944 (0,0) (255823530841, 71435877408) (257828610165, 76068429637) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (257828610165, 76068429637) = (259745130233, 80821887219) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3200 (0,0) = (259745130233, 80821887219) :=
  @joinHigh rowCost 4096 128 3072 (0,0) (257828610165, 76068429637) (259745130233, 80821887219) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (259745130233, 80821887219) = (261574067928, 85698969059) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3328 (0,0) = (261574067928, 85698969059) :=
  @joinHigh rowCost 3968 128 3200 (0,0) (259745130233, 80821887219) (261574067928, 85698969059) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (261574067928, 85698969059) = (263321813735, 90702916641) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3456 (0,0) = (263321813735, 90702916641) :=
  @joinHigh rowCost 3840 128 3328 (0,0) (261574067928, 85698969059) (263321813735, 90702916641) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (263321813735, 90702916641) = (264990981344, 95836919159) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3584 (0,0) = (264990981344, 95836919159) :=
  @joinHigh rowCost 3712 128 3456 (0,0) (263321813735, 90702916641) (264990981344, 95836919159) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (264990981344, 95836919159) = (266583176961, 101104728464) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3712 (0,0) = (266583176961, 101104728464) :=
  @joinHigh rowCost 3584 128 3584 (0,0) (264990981344, 95836919159) (266583176961, 101104728464) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (266583176961, 101104728464) = (268105558513, 106510237315) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3840 (0,0) = (268105558513, 106510237315) :=
  @joinHigh rowCost 3456 128 3712 (0,0) (266583176961, 101104728464) (268105558513, 106510237315) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (268105558513, 106510237315) = (269623324069, 112058197147) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3968 (0,0) = (269623324069, 112058197147) :=
  @joinHigh rowCost 3328 128 3840 (0,0) (268105558513, 106510237315) (269623324069, 112058197147) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (269623324069, 112058197147) = (271252851678, 117756411323) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4096 (0,0) = (271252851678, 117756411323) :=
  @joinHigh rowCost 3200 128 3968 (0,0) (269623324069, 112058197147) (271252851678, 117756411323) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (271252851678, 117756411323) = (272853576702, 123611863487) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4224 (0,0) = (272853576702, 123611863487) :=
  @joinHigh rowCost 3072 128 4096 (0,0) (271252851678, 117756411323) (272853576702, 123611863487) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (272853576702, 123611863487) = (274479810421, 129632003355) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4352 (0,0) = (274479810421, 129632003355) :=
  @joinHigh rowCost 2944 128 4224 (0,0) (272853576702, 123611863487) (274479810421, 129632003355) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (274479810421, 129632003355) = (276118256634, 135824001994) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4480 (0,0) = (276118256634, 135824001994) :=
  @joinHigh rowCost 2816 128 4352 (0,0) (274479810421, 129632003355) (276118256634, 135824001994) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (276118256634, 135824001994) = (277716494087, 142195372986) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4608 (0,0) = (277716494087, 142195372986) :=
  @joinHigh rowCost 2688 128 4480 (0,0) (276118256634, 135824001994) (277716494087, 142195372986) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (277716494087, 142195372986) = (279284986735, 148754048792) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4736 (0,0) = (279284986735, 148754048792) :=
  @joinHigh rowCost 2560 128 4608 (0,0) (277716494087, 142195372986) (279284986735, 148754048792) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (279284986735, 148754048792) = (280848200913, 155508491412) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4864 (0,0) = (280848200913, 155508491412) :=
  @joinHigh rowCost 2432 128 4736 (0,0) (279284986735, 148754048792) (280848200913, 155508491412) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (280848200913, 155508491412) = (282367802514, 162467577502) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4992 (0,0) = (282367802514, 162467577502) :=
  @joinHigh rowCost 2304 128 4864 (0,0) (280848200913, 155508491412) (282367802514, 162467577502) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (282367802514, 162467577502) = (283847087848, 169640829281) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 5120 (0,0) = (283847087848, 169640829281) :=
  @joinHigh rowCost 2176 128 4992 (0,0) (282367802514, 162467577502) (283847087848, 169640829281) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (283847087848, 169640829281) = (285314687166, 177038649554) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 5248 (0,0) = (285314687166, 177038649554) :=
  @joinHigh rowCost 2048 128 5120 (0,0) (283847087848, 169640829281) (285314687166, 177038649554) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (285314687166, 177038649554) = (286734009801, 184672038677) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 5376 (0,0) = (286734009801, 184672038677) :=
  @joinHigh rowCost 1920 128 5248 (0,0) (285314687166, 177038649554) (286734009801, 184672038677) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (286734009801, 184672038677) = (288117571848, 192553051354) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 5504 (0,0) = (288117571848, 192553051354) :=
  @joinHigh rowCost 1792 128 5376 (0,0) (286734009801, 184672038677) (288117571848, 192553051354) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (288117571848, 192553051354) = (289488218901, 200694723843) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 5632 (0,0) = (289488218901, 200694723843) :=
  @joinHigh rowCost 1664 128 5504 (0,0) (288117571848, 192553051354) (289488218901, 200694723843) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (289488218901, 200694723843) = (290803674583, 209111139349) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 5760 (0,0) = (290803674583, 209111139349) :=
  @joinHigh rowCost 1536 128 5632 (0,0) (289488218901, 200694723843) (290803674583, 209111139349) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (290803674583, 209111139349) = (292095597018, 217817899120) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 5888 (0,0) = (292095597018, 217817899120) :=
  @joinHigh rowCost 1408 128 5760 (0,0) (290803674583, 209111139349) (292095597018, 217817899120) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (292095597018, 217817899120) = (293372122443, 226831865113) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6016 (0,0) = (293372122443, 226831865113) :=
  @joinHigh rowCost 1280 128 5888 (0,0) (292095597018, 217817899120) (293372122443, 226831865113) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (293372122443, 226831865113) = (294588674272, 236171417626) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6144 (0,0) = (294588674272, 236171417626) :=
  @joinHigh rowCost 1152 128 6016 (0,0) (293372122443, 226831865113) (294588674272, 236171417626) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (294588674272, 236171417626) = (295793716751, 245857158018) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6272 (0,0) = (295793716751, 245857158018) :=
  @joinHigh rowCost 1024 128 6144 (0,0) (294588674272, 236171417626) (295793716751, 245857158018) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (295793716751, 245857158018) = (296970027797, 255911420110) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6400 (0,0) = (296970027797, 255911420110) :=
  @joinHigh rowCost 896 128 6272 (0,0) (295793716751, 245857158018) (296970027797, 255911420110) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (296970027797, 255911420110) = (298106143258, 266359054390) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6528 (0,0) = (298106143258, 266359054390) :=
  @joinHigh rowCost 768 128 6400 (0,0) (296970027797, 255911420110) (298106143258, 266359054390) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (298106143258, 266359054390) = (299231262803, 277227783474) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6656 (0,0) = (299231262803, 277227783474) :=
  @joinHigh rowCost 640 128 6528 (0,0) (298106143258, 266359054390) (299231262803, 277227783474) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (299231262803, 277227783474) = (300314600098, 288548234468) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6784 (0,0) = (300314600098, 288548234468) :=
  @joinHigh rowCost 512 128 6656 (0,0) (299231262803, 277227783474) (300314600098, 288548234468) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (300314600098, 288548234468) = (301376688326, 300354947421) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6912 (0,0) = (301376688326, 300354947421) :=
  @joinHigh rowCost 384 128 6784 (0,0) (300314600098, 288548234468) (301376688326, 300354947421) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (301376688326, 300354947421) = (302423221088, 312686550200) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7040 (0,0) = (302423221088, 312686550200) :=
  @joinHigh rowCost 256 128 6912 (0,0) (301376688326, 300354947421) (302423221088, 312686550200) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (302423221088, 312686550200) = (303634666137, 325591367129) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7168 (0,0) = (303634666137, 325591367129) :=
  @joinHigh rowCost 128 128 7040 (0,0) (302423221088, 312686550200) (303634666137, 325591367129) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (303634666137, 325591367129) = (305060650281, 339129941929) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7296 (0,0) = (305060650281, 339129941929) :=
  @joinHigh rowCost 0 128 7168 (0,0) (303634666137, 325591367129) (305060650281, 339129941929) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592463980107 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 571654986139 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 136860267 := by decide +kernel

theorem net_word : ((592463980107*(Y row-256)/Y row:ℕ):ℤ) - 571654986139 -
    squareWords row.lo row.hi row.bits Grid.Q = 5673045597 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 268) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^79-1 ≤ n) (upper : n ≤ 2^80-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=79) (upper:=80)
    (by omega : 2^79 ≤ n+1) (by omega : n+1 ≤ 2^80)
  have fit : packetCount (profile4096.row index) ≤ 268 := by decide
  exact @row_from_prefix theta root index 268 checked fit positive n score

end R25

end OppermannP2.HalfGreaves.CachedProfile.Family9600
