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

namespace R30

abbrev index : Fin 16 := ⟨9, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20117856867 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20117856867 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18732126937 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38849983804 :=
  @joinLow rowCost 1536 0 64 64 20117856867 18732126937 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17363991683 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56213975487 :=
  @joinLow rowCost 1536 0 128 64 38849983804 17363991683 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16375632920 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72589608407 :=
  @joinLow rowCost 1536 0 192 64 56213975487 16375632920 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15044804985 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87634413392 :=
  @joinLow rowCost 1536 0 256 64 72589608407 15044804985 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13925036413 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101559449805 :=
  @joinLow rowCost 1536 0 320 64 87634413392 13925036413 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13168296834 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114727746639 :=
  @joinLow rowCost 1536 0 384 64 101559449805 13168296834 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12320988675 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127048735314 :=
  @joinLow rowCost 1536 0 448 64 114727746639 12320988675 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11625462496 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 138674197810 :=
  @joinLow rowCost 1536 0 512 64 127048735314 11625462496 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10923844899 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 149598042709 :=
  @joinLow rowCost 1536 0 576 64 138674197810 10923844899 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10307989798 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 159906032507 :=
  @joinLow rowCost 1536 0 640 64 149598042709 10307989798 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9764756202 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 169670788709 :=
  @joinLow rowCost 1536 0 704 64 159906032507 9764756202 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9284056937 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 178954845646 :=
  @joinLow rowCost 1536 0 768 64 169670788709 9284056937 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8825792543 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 187780638189 :=
  @joinLow rowCost 1536 0 832 64 178954845646 8825792543 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8399703406 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 196180341595 :=
  @joinLow rowCost 1536 0 896 64 187780638189 8399703406 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8030856192 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 204211197787 :=
  @joinLow rowCost 1536 0 960 64 196180341595 8030856192 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7701982067 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 211913179854 :=
  @joinLow rowCost 1536 0 1024 64 204211197787 7701982067 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7387756486 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 219300936340 :=
  @joinLow rowCost 1536 0 1088 64 211913179854 7387756486 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7110845341 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 226411781681 :=
  @joinLow rowCost 1536 0 1152 64 219300936340 7110845341 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6863778286 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 233275559967 :=
  @joinLow rowCost 1536 0 1216 64 226411781681 6863778286 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (0, 0) = (107589406474, 973624862) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 128 (0,0) = (107589406474, 973624862) :=
  high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (107589406474, 973624862) = (114202797366, 2354625028) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 256 (0,0) = (114202797366, 2354625028) :=
  @joinHigh rowCost 7680 128 128 (0,0) (107589406474, 973624862) (114202797366, 2354625028) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (114202797366, 2354625028) = (125442074344, 3852165681) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 384 (0,0) = (125442074344, 3852165681) :=
  @joinHigh rowCost 7552 128 256 (0,0) (114202797366, 2354625028) (125442074344, 3852165681) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (125442074344, 3852165681) = (146529417903, 5561122644) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 512 (0,0) = (146529417903, 5561122644) :=
  @joinHigh rowCost 7424 128 384 (0,0) (125442074344, 3852165681) (146529417903, 5561122644) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (146529417903, 5561122644) = (157203131049, 7527170117) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 640 (0,0) = (157203131049, 7527170117) :=
  @joinHigh rowCost 7296 128 512 (0,0) (146529417903, 5561122644) (157203131049, 7527170117) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (157203131049, 7527170117) = (169732118157, 9627341328) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 768 (0,0) = (169732118157, 9627341328) :=
  @joinHigh rowCost 7168 128 640 (0,0) (157203131049, 7527170117) (169732118157, 9627341328) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (169732118157, 9627341328) = (175816082892, 11851703415) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 896 (0,0) = (175816082892, 11851703415) :=
  @joinHigh rowCost 7040 128 768 (0,0) (169732118157, 9627341328) (175816082892, 11851703415) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (175816082892, 11851703415) = (184197075694, 14224711568) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1024 (0,0) = (184197075694, 14224711568) :=
  @joinHigh rowCost 6912 128 896 (0,0) (175816082892, 11851703415) (184197075694, 14224711568) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (184197075694, 14224711568) = (189007294937, 16698993296) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1152 (0,0) = (189007294937, 16698993296) :=
  @joinHigh rowCost 6784 128 1024 (0,0) (184197075694, 14224711568) (189007294937, 16698993296) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (189007294937, 16698993296) = (193693749114, 19272898572) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1280 (0,0) = (193693749114, 19272898572) :=
  @joinHigh rowCost 6656 128 1152 (0,0) (189007294937, 16698993296) (193693749114, 19272898572) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (193693749114, 19272898572) = (199970143590, 21959586899) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1408 (0,0) = (199970143590, 21959586899) :=
  @joinHigh rowCost 6528 128 1280 (0,0) (193693749114, 19272898572) (199970143590, 21959586899) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (199970143590, 21959586899) = (205494672229, 24764566461) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1536 (0,0) = (205494672229, 24764566461) :=
  @joinHigh rowCost 6400 128 1408 (0,0) (199970143590, 21959586899) (205494672229, 24764566461) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (205494672229, 24764566461) = (210343857807, 27681213269) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1664 (0,0) = (210343857807, 27681213269) :=
  @joinHigh rowCost 6272 128 1536 (0,0) (205494672229, 24764566461) (210343857807, 27681213269) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (210343857807, 27681213269) = (215025321511, 30707949270) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1792 (0,0) = (215025321511, 30707949270) :=
  @joinHigh rowCost 6144 128 1664 (0,0) (210343857807, 27681213269) (215025321511, 30707949270) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (215025321511, 30707949270) = (218980898905, 33837537658) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1920 (0,0) = (218980898905, 33837537658) :=
  @joinHigh rowCost 6016 128 1792 (0,0) (215025321511, 30707949270) (218980898905, 33837537658) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (218980898905, 33837537658) = (222653978854, 37069201894) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2048 (0,0) = (222653978854, 37069201894) :=
  @joinHigh rowCost 5888 128 1920 (0,0) (218980898905, 33837537658) (222653978854, 37069201894) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (222653978854, 37069201894) = (225944163342, 40398797965) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2176 (0,0) = (225944163342, 40398797965) :=
  @joinHigh rowCost 5760 128 2048 (0,0) (222653978854, 37069201894) (225944163342, 40398797965) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (225944163342, 40398797965) = (228941835195, 43825316020) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2304 (0,0) = (228941835195, 43825316020) :=
  @joinHigh rowCost 5632 128 2176 (0,0) (225944163342, 40398797965) (228941835195, 43825316020) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (228941835195, 43825316020) = (231700171162, 47347564944) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2432 (0,0) = (231700171162, 47347564944) :=
  @joinHigh rowCost 5504 128 2304 (0,0) (228941835195, 43825316020) (231700171162, 47347564944) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (231700171162, 47347564944) = (234185184693, 50964521525) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2560 (0,0) = (234185184693, 50964521525) :=
  @joinHigh rowCost 5376 128 2432 (0,0) (231700171162, 47347564944) (234185184693, 50964521525) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (234185184693, 50964521525) = (236481967464, 54675642935) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2688 (0,0) = (236481967464, 54675642935) :=
  @joinHigh rowCost 5248 128 2560 (0,0) (234185184693, 50964521525) (236481967464, 54675642935) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (236481967464, 54675642935) = (238592492516, 58481045720) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2816 (0,0) = (238592492516, 58481045720) :=
  @joinHigh rowCost 5120 128 2688 (0,0) (236481967464, 54675642935) (238592492516, 58481045720) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (238592492516, 58481045720) = (240595939719, 62381523333) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2944 (0,0) = (240595939719, 62381523333) :=
  @joinHigh rowCost 4992 128 2816 (0,0) (238592492516, 58481045720) (240595939719, 62381523333) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (240595939719, 62381523333) = (242481669084, 66378217867) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3072 (0,0) = (242481669084, 66378217867) :=
  @joinHigh rowCost 4864 128 2944 (0,0) (240595939719, 62381523333) (242481669084, 66378217867) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (242481669084, 66378217867) = (244284110577, 70473011331) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3200 (0,0) = (244284110577, 70473011331) :=
  @joinHigh rowCost 4736 128 3072 (0,0) (242481669084, 66378217867) (244284110577, 70473011331) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (244284110577, 70473011331) = (246004182933, 74667708447) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3328 (0,0) = (246004182933, 74667708447) :=
  @joinHigh rowCost 4608 128 3200 (0,0) (244284110577, 70473011331) (246004182933, 74667708447) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (246004182933, 74667708447) = (247647896251, 78964523411) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3456 (0,0) = (247647896251, 78964523411) :=
  @joinHigh rowCost 4480 128 3328 (0,0) (246004182933, 74667708447) (247647896251, 78964523411) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (247647896251, 78964523411) = (249217708645, 83365581228) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3584 (0,0) = (249217708645, 83365581228) :=
  @joinHigh rowCost 4352 128 3456 (0,0) (247647896251, 78964523411) (249217708645, 83365581228) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (249217708645, 83365581228) = (250715130713, 87873441195) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3712 (0,0) = (250715130713, 87873441195) :=
  @joinHigh rowCost 4224 128 3584 (0,0) (249217708645, 83365581228) (250715130713, 87873441195) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (250715130713, 87873441195) = (252146894316, 92490729560) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3840 (0,0) = (252146894316, 92490729560) :=
  @joinHigh rowCost 4096 128 3712 (0,0) (250715130713, 87873441195) (252146894316, 92490729560) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (252146894316, 92490729560) = (253574316684, 97220746379) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3968 (0,0) = (253574316684, 97220746379) :=
  @joinHigh rowCost 3968 128 3840 (0,0) (252146894316, 92490729560) (253574316684, 97220746379) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (253574316684, 97220746379) = (255106848602, 102069321825) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4096 (0,0) = (255106848602, 102069321825) :=
  @joinHigh rowCost 3840 128 3968 (0,0) (253574316684, 97220746379) (255106848602, 102069321825) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (255106848602, 102069321825) = (256612292375, 107041502563) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4224 (0,0) = (256612292375, 107041502563) :=
  @joinHigh rowCost 3712 128 4096 (0,0) (255106848602, 102069321825) (256612292375, 107041502563) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (256612292375, 107041502563) = (258141726468, 112142639533) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4352 (0,0) = (258141726468, 112142639533) :=
  @joinHigh rowCost 3584 128 4224 (0,0) (256612292375, 107041502563) (258141726468, 112142639533) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (258141726468, 112142639533) = (259682646120, 117377747696) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4480 (0,0) = (259682646120, 117377747696) :=
  @joinHigh rowCost 3456 128 4352 (0,0) (258141726468, 112142639533) (259682646120, 117377747696) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (259682646120, 117377747696) = (261185750391, 122752023989) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4608 (0,0) = (261185750391, 122752023989) :=
  @joinHigh rowCost 3328 128 4480 (0,0) (259682646120, 117377747696) (261185750391, 122752023989) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (261185750391, 122752023989) = (262660880381, 128270899735) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4736 (0,0) = (262660880381, 128270899735) :=
  @joinHigh rowCost 3200 128 4608 (0,0) (261185750391, 122752023989) (262660880381, 128270899735) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (262660880381, 128270899735) = (264131046097, 133940119712) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4864 (0,0) = (264131046097, 133940119712) :=
  @joinHigh rowCost 3072 128 4736 (0,0) (262660880381, 128270899735) (264131046097, 133940119712) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (264131046097, 133940119712) = (265560195221, 139765629780) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4992 (0,0) = (265560195221, 139765629780) :=
  @joinHigh rowCost 2944 128 4864 (0,0) (264131046097, 133940119712) (265560195221, 139765629780) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (265560195221, 139765629780) = (266951427857, 145753752784) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 5120 (0,0) = (266951427857, 145753752784) :=
  @joinHigh rowCost 2816 128 4992 (0,0) (265560195221, 139765629780) (266951427857, 145753752784) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (266951427857, 145753752784) = (268331670073, 151911362824) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 5248 (0,0) = (268331670073, 151911362824) :=
  @joinHigh rowCost 2688 128 5120 (0,0) (266951427857, 145753752784) (268331670073, 151911362824) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (268331670073, 151911362824) = (269666509218, 158245624391) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 5376 (0,0) = (269666509218, 158245624391) :=
  @joinHigh rowCost 2560 128 5248 (0,0) (268331670073, 151911362824) (269666509218, 158245624391) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (269666509218, 158245624391) = (270967716381, 164764344072) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 5504 (0,0) = (270967716381, 164764344072) :=
  @joinHigh rowCost 2432 128 5376 (0,0) (269666509218, 158245624391) (270967716381, 164764344072) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (270967716381, 164764344072) = (272256777300, 171475875881) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 5632 (0,0) = (272256777300, 171475875881) :=
  @joinHigh rowCost 2304 128 5504 (0,0) (270967716381, 164764344072) (272256777300, 171475875881) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (272256777300, 171475875881) = (273493932048, 178389137109) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 5760 (0,0) = (273493932048, 178389137109) :=
  @joinHigh rowCost 2176 128 5632 (0,0) (272256777300, 171475875881) (273493932048, 178389137109) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (273493932048, 178389137109) = (274708954338, 185513949817) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 5888 (0,0) = (274708954338, 185513949817) :=
  @joinHigh rowCost 2048 128 5760 (0,0) (273493932048, 178389137109) (274708954338, 185513949817) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (274708954338, 185513949817) = (275909496107, 192860775214) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6016 (0,0) = (275909496107, 192860775214) :=
  @joinHigh rowCost 1920 128 5888 (0,0) (274708954338, 185513949817) (275909496107, 192860775214) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (275909496107, 192860775214) = (277053634137, 200440863365) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6144 (0,0) = (277053634137, 200440863365) :=
  @joinHigh rowCost 1792 128 6016 (0,0) (275909496107, 192860775214) (277053634137, 200440863365) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (277053634137, 200440863365) = (278186947897, 208266748310) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6272 (0,0) = (278186947897, 208266748310) :=
  @joinHigh rowCost 1664 128 6144 (0,0) (277053634137, 200440863365) (278186947897, 208266748310) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (278186947897, 208266748310) = (279293240428, 216351761778) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6400 (0,0) = (279293240428, 216351761778) :=
  @joinHigh rowCost 1536 128 6272 (0,0) (278186947897, 208266748310) (279293240428, 216351761778) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (279293240428, 216351761778) = (280361729969, 224710561884) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6528 (0,0) = (280361729969, 224710561884) :=
  @joinHigh rowCost 1408 128 6400 (0,0) (279293240428, 216351761778) (280361729969, 224710561884) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (280361729969, 224710561884) = (281419878112, 233359287166) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6656 (0,0) = (281419878112, 233359287166) :=
  @joinHigh rowCost 1280 128 6528 (0,0) (280361729969, 224710561884) (281419878112, 233359287166) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (281419878112, 233359287166) = (282438731045, 242315427385) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6784 (0,0) = (282438731045, 242315427385) :=
  @joinHigh rowCost 1152 128 6656 (0,0) (281419878112, 233359287166) (282438731045, 242315427385) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (282438731045, 242315427385) = (283437599735, 251598435165) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6912 (0,0) = (283437599735, 251598435165) :=
  @joinHigh rowCost 1024 128 6784 (0,0) (282438731045, 242315427385) (283437599735, 251598435165) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (283437599735, 251598435165) = (284421838880, 261229629261) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7040 (0,0) = (284421838880, 261229629261) :=
  @joinHigh rowCost 896 128 6912 (0,0) (283437599735, 251598435165) (284421838880, 261229629261) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (284421838880, 261229629261) = (285561174105, 271236261985) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7168 (0,0) = (285561174105, 271236261985) :=
  @joinHigh rowCost 768 128 7040 (0,0) (284421838880, 261229629261) (285561174105, 271236261985) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (285561174105, 271236261985) = (286902278241, 281653003999) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7296 (0,0) = (286902278241, 281653003999) :=
  @joinHigh rowCost 640 128 7168 (0,0) (285561174105, 271236261985) (286902278241, 281653003999) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (286902278241, 281653003999) = (288428732017, 292518045585) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7424 (0,0) = (288428732017, 292518045585) :=
  @joinHigh rowCost 512 128 7296 (0,0) (286902278241, 281653003999) (288428732017, 292518045585) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (288428732017, 292518045585) = (290126058439, 303873476792) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7552 (0,0) = (290126058439, 303873476792) :=
  @joinHigh rowCost 384 128 7424 (0,0) (288428732017, 292518045585) (290126058439, 303873476792) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (290126058439, 303873476792) = (291980847697, 315765981946) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7680 (0,0) = (291980847697, 315765981946) :=
  @joinHigh rowCost 256 128 7552 (0,0) (290126058439, 303873476792) (291980847697, 315765981946) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (291980847697, 315765981946) = (293981103371, 328247676901) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7808 (0,0) = (293981103371, 328247676901) :=
  @joinHigh rowCost 128 128 7680 (0,0) (291980847697, 315765981946) (293981103371, 328247676901) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (293981103371, 328247676901) = (296115738893, 341377123894) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7936 (0,0) = (296115738893, 341377123894) :=
  @joinHigh rowCost 0 128 7808 (0,0) (293981103371, 328247676901) (296115738893, 341377123894) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465403019 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 574686545360 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 127265789 := by decide +kernel

theorem net_word : ((592465403019*(Y row-256)/Y row:ℕ):ℤ) - 574686545360 -
    squareWords row.lo row.hi row.bits Grid.Q = 3545272750 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 288) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^84-1 ≤ n) (upper : n ≤ 2^85-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=84) (upper:=85)
    (by omega : 2^84 ≤ n+1) (by omega : n+1 ≤ 2^85)
  have fit : packetCount (profile4096.row index) ≤ 288 := by decide
  exact @row_from_prefix theta root index 288 checked fit positive n score

end R30

end OppermannP2.HalfGreaves.CachedProfile.Family9600
