import OppermannP2.HalfGreavesFamily9216Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open Reduced (Y Z lowPart joinLow highAcc joinHigh markWord)

namespace R20
def row := firstFamilyRow ⟨19,by decide⟩
noncomputable def rowCost := boundCost bounds ⟨19,by decide⟩

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1280 0 64 = 28392534458 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1280 0 64 = 28392534458 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1280 64 64 = 26897548197 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1280 0 128 = 55290082655 :=
  @joinLow rowCost 1280 0 64 64 28392534458 26897548197 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1280 128 64 = 24544786241 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1280 0 192 = 79834868896 :=
  @joinLow rowCost 1280 0 128 64 55290082655 24544786241 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1280 192 64 = 22157043696 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1280 0 256 = 101991912592 :=
  @joinLow rowCost 1280 0 192 64 79834868896 22157043696 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1280 256 64 = 20197709317 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1280 0 320 = 122189621909 :=
  @joinLow rowCost 1280 0 256 64 101991912592 20197709317 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1280 320 64 = 18811144997 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1280 0 384 = 141000766906 :=
  @joinLow rowCost 1280 0 320 64 122189621909 18811144997 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1280 384 64 = 17444206841 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1280 0 448 = 158444973747 :=
  @joinLow rowCost 1280 0 384 64 141000766906 17444206841 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1280 448 64 = 16461548598 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1280 0 512 = 174906522345 :=
  @joinLow rowCost 1280 0 448 64 158444973747 16461548598 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1280 512 64 = 15138006822 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1280 0 576 = 190044529167 :=
  @joinLow rowCost 1280 0 512 64 174906522345 15138006822 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1280 576 64 = 14029685640 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1280 0 640 = 204074214807 :=
  @joinLow rowCost 1280 0 576 64 190044529167 14029685640 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1280 640 64 = 13290357396 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1280 0 704 = 217364572203 :=
  @joinLow rowCost 1280 0 640 64 204074214807 13290357396 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1280 704 64 = 12462983089 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1280 0 768 = 229827555292 :=
  @joinLow rowCost 1280 0 704 64 217364572203 12462983089 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1280 768 64 = 11791686166 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1280 0 832 = 241619241458 :=
  @joinLow rowCost 1280 0 768 64 229827555292 11791686166 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1280 832 64 = 11116465001 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1280 0 896 = 252735706459 :=
  @joinLow rowCost 1280 0 832 64 241619241458 11116465001 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1280 896 64 = 10572997657 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1280 0 960 = 263308704116 :=
  @joinLow rowCost 1280 0 896 64 252735706459 10572997657 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1280 960 64 = 10216245039 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1280 0 1024 = 273524949155 :=
  @joinLow rowCost 1280 0 960 64 263308704116 10216245039 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1280 1024 64 = 9892676565 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1280 0 1088 = 283417625720 :=
  @joinLow rowCost 1280 0 1024 64 273524949155 9892676565 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1280 1088 64 = 9563188887 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1280 0 1152 = 292980814607 :=
  @joinLow rowCost 1280 0 1088 64 283417625720 9563188887 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1280 1152 64 = 9240179004 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1280 0 1216 = 302220993611 :=
  @joinLow rowCost 1280 0 1152 64 292980814607 9240179004 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1280 1216 64 = 8954089734 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1280 0 1280 = 311175083345 :=
  @joinLow rowCost 1280 0 1216 64 302220993611 8954089734 throughLow1216 low1216

set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1280 1280 64 = 8689092788 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1280 0 1344 = 319864176133 :=
  @joinLow rowCost 1280 0 1280 64 311175083345 8689092788 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1280 1344 64 = 8418724516 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1280 0 1408 = 328282900649 :=
  @joinLow rowCost 1280 0 1344 64 319864176133 8418724516 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1280 1408 64 = 8170339927 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1280 0 1472 = 336453240576 :=
  @joinLow rowCost 1280 0 1408 64 328282900649 8170339927 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1280 1472 64 = 7937339132 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1280 0 1536 = 344390579708 :=
  @joinLow rowCost 1280 0 1472 64 336453240576 7937339132 throughLow1472 low1472


set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (0, 0) = (122128515457, 1255737477) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 128 (0,0) = (122128515457, 1255737477) :=
  high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (122128515457, 1255737477) = (129635607820, 3039603778) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 256 (0,0) = (129635607820, 3039603778) :=
  @joinHigh rowCost 6400 128 128 (0,0) (122128515457, 1255737477) (129635607820, 3039603778) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (129635607820, 3039603778) = (142393706012, 4977305029) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 384 (0,0) = (142393706012, 4977305029) :=
  @joinHigh rowCost 6272 128 256 (0,0) (129635607820, 3039603778) (142393706012, 4977305029) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (142393706012, 4977305029) = (166330690593, 7192439661) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 512 (0,0) = (166330690593, 7192439661) :=
  @joinHigh rowCost 6144 128 384 (0,0) (142393706012, 4977305029) (166330690593, 7192439661) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (166330690593, 7192439661) = (178446797407, 9745319930) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 640 (0,0) = (178446797407, 9745319930) :=
  @joinHigh rowCost 6016 128 512 (0,0) (166330690593, 7192439661) (178446797407, 9745319930) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (178446797407, 9745319930) = (192668890880, 12477390205) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 768 (0,0) = (192668890880, 12477390205) :=
  @joinHigh rowCost 5888 128 640 (0,0) (178446797407, 9745319930) (192668890880, 12477390205) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (192668890880, 12477390205) = (199575013013, 15376463587) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 896 (0,0) = (199575013013, 15376463587) :=
  @joinHigh rowCost 5760 128 768 (0,0) (192668890880, 12477390205) (199575013013, 15376463587) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (199575013013, 15376463587) = (209088572410, 18475268047) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1024 (0,0) = (209088572410, 18475268047) :=
  @joinHigh rowCost 5632 128 896 (0,0) (199575013013, 15376463587) (209088572410, 18475268047) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (209088572410, 18475268047) = (214548821280, 21712771361) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1152 (0,0) = (214548821280, 21712771361) :=
  @joinHigh rowCost 5504 128 1024 (0,0) (209088572410, 18475268047) (214548821280, 21712771361) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (214548821280, 21712771361) = (219868580075, 25087540303) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1280 (0,0) = (219868580075, 25087540303) :=
  @joinHigh rowCost 5376 128 1152 (0,0) (214548821280, 21712771361) (219868580075, 25087540303) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (219868580075, 25087540303) = (226993135967, 28617639466) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1408 (0,0) = (226993135967, 28617639466) :=
  @joinHigh rowCost 5248 128 1280 (0,0) (219868580075, 25087540303) (226993135967, 28617639466) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (226993135967, 28617639466) = (233264222530, 32311185690) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1536 (0,0) = (233264222530, 32311185690) :=
  @joinHigh rowCost 5120 128 1408 (0,0) (226993135967, 28617639466) (233264222530, 32311185690) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (233264222530, 32311185690) = (238768703457, 36160385556) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1664 (0,0) = (238768703457, 36160385556) :=
  @joinHigh rowCost 4992 128 1536 (0,0) (233264222530, 32311185690) (238768703457, 36160385556) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (238768703457, 36160385556) = (244082797391, 40164109411) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1792 (0,0) = (244082797391, 40164109411) :=
  @joinHigh rowCost 4864 128 1664 (0,0) (238768703457, 36160385556) (244082797391, 40164109411) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (244082797391, 40164109411) = (248572912271, 44313754597) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1920 (0,0) = (248572912271, 44313754597) :=
  @joinHigh rowCost 4736 128 1792 (0,0) (244082797391, 40164109411) (248572912271, 44313754597) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (248572912271, 44313754597) = (252742354374, 48609286541) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2048 (0,0) = (252742354374, 48609286541) :=
  @joinHigh rowCost 4608 128 1920 (0,0) (248572912271, 44313754597) (252742354374, 48609286541) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (252742354374, 48609286541) = (256477158389, 53046227888) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2176 (0,0) = (256477158389, 53046227888) :=
  @joinHigh rowCost 4480 128 2048 (0,0) (252742354374, 48609286541) (256477158389, 53046227888) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (256477158389, 53046227888) = (259879921032, 57624299970) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2304 (0,0) = (259879921032, 57624299970) :=
  @joinHigh rowCost 4352 128 2176 (0,0) (256477158389, 53046227888) (259879921032, 57624299970) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (259879921032, 57624299970) = (263011005102, 62343028779) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2432 (0,0) = (263011005102, 62343028779) :=
  @joinHigh rowCost 4224 128 2304 (0,0) (259879921032, 57624299970) (263011005102, 62343028779) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (263011005102, 62343028779) = (265831831273, 67202213352) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2560 (0,0) = (265831831273, 67202213352) :=
  @joinHigh rowCost 4096 128 2432 (0,0) (263011005102, 62343028779) (265831831273, 67202213352) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (265831831273, 67202213352) = (268438990094, 72202354918) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2688 (0,0) = (268438990094, 72202354918) :=
  @joinHigh rowCost 3968 128 2560 (0,0) (265831831273, 67202213352) (268438990094, 72202354918) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (268438990094, 72202354918) = (270834721234, 77344908836) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2816 (0,0) = (270834721234, 77344908836) :=
  @joinHigh rowCost 3840 128 2688 (0,0) (268438990094, 72202354918) (270834721234, 77344908836) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (270834721234, 77344908836) = (273108904546, 82632325848) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2944 (0,0) = (273108904546, 82632325848) :=
  @joinHigh rowCost 3712 128 2816 (0,0) (270834721234, 77344908836) (273108904546, 82632325848) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (273108904546, 82632325848) = (275249462204, 88067622357) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3072 (0,0) = (275249462204, 88067622357) :=
  @joinHigh rowCost 3584 128 2944 (0,0) (273108904546, 82632325848) (275249462204, 88067622357) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (275249462204, 88067622357) = (277354888022, 93655231164) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3200 (0,0) = (277354888022, 93655231164) :=
  @joinHigh rowCost 3456 128 3072 (0,0) (275249462204, 88067622357) (277354888022, 93655231164) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (277354888022, 93655231164) = (279610132462, 99403686252) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3328 (0,0) = (279610132462, 99403686252) :=
  @joinHigh rowCost 3328 128 3200 (0,0) (277354888022, 93655231164) (279610132462, 99403686252) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (279610132462, 99403686252) = (281938974036, 105321935098) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3456 (0,0) = (281938974036, 105321935098) :=
  @joinHigh rowCost 3200 128 3328 (0,0) (279610132462, 99403686252) (281938974036, 105321935098) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (281938974036, 105321935098) = (284313358817, 111417699460) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3584 (0,0) = (284313358817, 111417699460) :=
  @joinHigh rowCost 3072 128 3456 (0,0) (281938974036, 105321935098) (284313358817, 111417699460) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (284313358817, 111417699460) = (286606298165, 117698433790) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3712 (0,0) = (286606298165, 117698433790) :=
  @joinHigh rowCost 2944 128 3584 (0,0) (284313358817, 111417699460) (286606298165, 117698433790) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (286606298165, 117698433790) = (288880967548, 124172179532) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3840 (0,0) = (288880967548, 124172179532) :=
  @joinHigh rowCost 2816 128 3712 (0,0) (286606298165, 117698433790) (288880967548, 124172179532) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (288880967548, 124172179532) = (291139613774, 130846710454) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3968 (0,0) = (291139613774, 130846710454) :=
  @joinHigh rowCost 2688 128 3840 (0,0) (288880967548, 124172179532) (291139613774, 130846710454) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (291139613774, 130846710454) = (293312126758, 137730030275) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4096 (0,0) = (293312126758, 137730030275) :=
  @joinHigh rowCost 2560 128 3968 (0,0) (291139613774, 130846710454) (293312126758, 137730030275) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (293312126758, 137730030275) = (295414768090, 144830762275) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4224 (0,0) = (295414768090, 144830762275) :=
  @joinHigh rowCost 2432 128 4096 (0,0) (293312126758, 137730030275) (295414768090, 144830762275) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (295414768090, 144830762275) = (297484672537, 152158292022) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4352 (0,0) = (297484672537, 152158292022) :=
  @joinHigh rowCost 2304 128 4224 (0,0) (295414768090, 144830762275) (297484672537, 152158292022) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (297484672537, 152158292022) = (299471003397, 159722279210) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4480 (0,0) = (299471003397, 159722279210) :=
  @joinHigh rowCost 2176 128 4352 (0,0) (297484672537, 152158292022) (299471003397, 159722279210) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (299471003397, 159722279210) = (301384236052, 167533354634) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4608 (0,0) = (301384236052, 167533354634) :=
  @joinHigh rowCost 2048 128 4480 (0,0) (299471003397, 159722279210) (301384236052, 167533354634) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (301384236052, 167533354634) = (303266079676, 175603194338) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4736 (0,0) = (303266079676, 175603194338) :=
  @joinHigh rowCost 1920 128 4608 (0,0) (301384236052, 167533354634) (303266079676, 175603194338) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (303266079676, 175603194338) = (305062460207, 183944179762) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4864 (0,0) = (305062460207, 183944179762) :=
  @joinHigh rowCost 1792 128 4736 (0,0) (303266079676, 175603194338) (305062460207, 183944179762) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (305062460207, 183944179762) = (306803909112, 192570067993) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4992 (0,0) = (306803909112, 192570067993) :=
  @joinHigh rowCost 1664 128 4864 (0,0) (305062460207, 183944179762) (306803909112, 192570067993) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (306803909112, 192570067993) = (308515625797, 201495706213) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 5120 (0,0) = (308515625797, 201495706213) :=
  @joinHigh rowCost 1536 128 4992 (0,0) (306803909112, 192570067993) (308515625797, 201495706213) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (308515625797, 201495706213) = (310134016814, 210737179249) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 5248 (0,0) = (310134016814, 210737179249) :=
  @joinHigh rowCost 1408 128 5120 (0,0) (308515625797, 201495706213) (310134016814, 210737179249) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (310134016814, 210737179249) = (311773760723, 220313012165) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 5376 (0,0) = (311773760723, 220313012165) :=
  @joinHigh rowCost 1280 128 5248 (0,0) (310134016814, 210737179249) (311773760723, 220313012165) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (311773760723, 220313012165) = (313755148026, 230251199539) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 5504 (0,0) = (313755148026, 230251199539) :=
  @joinHigh rowCost 1152 128 5376 (0,0) (311773760723, 220313012165) (313755148026, 230251199539) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (313755148026, 230251199539) = (316088151772, 240587669814) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 5632 (0,0) = (316088151772, 240587669814) :=
  @joinHigh rowCost 1024 128 5504 (0,0) (313755148026, 230251199539) (316088151772, 240587669814) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (316088151772, 240587669814) = (318728449530, 251360393659) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 5760 (0,0) = (318728449530, 251360393659) :=
  @joinHigh rowCost 896 128 5632 (0,0) (316088151772, 240587669814) (318728449530, 251360393659) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (318728449530, 251360393659) = (321644632332, 262610059130) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 5888 (0,0) = (321644632332, 262610059130) :=
  @joinHigh rowCost 768 128 5760 (0,0) (318728449530, 251360393659) (321644632332, 262610059130) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (321644632332, 262610059130) = (324811534933, 274380823662) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6016 (0,0) = (324811534933, 274380823662) :=
  @joinHigh rowCost 640 128 5888 (0,0) (321644632332, 262610059130) (324811534933, 274380823662) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (324811534933, 274380823662) = (328206305570, 286720951277) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6144 (0,0) = (328206305570, 286720951277) :=
  @joinHigh rowCost 512 128 6016 (0,0) (324811534933, 274380823662) (328206305570, 286720951277) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (328206305570, 286720951277) = (331809052715, 299683565035) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6272 (0,0) = (331809052715, 299683565035) :=
  @joinHigh rowCost 384 128 6144 (0,0) (328206305570, 286720951277) (331809052715, 299683565035) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (331809052715, 299683565035) = (335601236487, 313327520810) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6400 (0,0) = (335601236487, 313327520810) :=
  @joinHigh rowCost 256 128 6272 (0,0) (331809052715, 299683565035) (335601236487, 313327520810) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (335601236487, 313327520810) = (339566351332, 327718459386) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6528 (0,0) = (339566351332, 327718459386) :=
  @joinHigh rowCost 128 128 6400 (0,0) (335601236487, 313327520810) (339566351332, 327718459386) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (339566351332, 327718459386) = (343689132413, 342930081238) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6656 (0,0) = (343689132413, 342930081238) :=
  @joinHigh rowCost 0 128 6528 (0,0) (339566351332, 327718459386) (343689132413, 342930081238) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 709368555435 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 687359962569 :=
  (markWord rowCost (Z row) (Y row) throughLow1536 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 584923856 := by decide +kernel

theorem net_word : ((709368555435*(Y row-256)/Y row:ℕ):ℤ) - 687359962569 -
    squareWords row.lo row.hi row.bits Grid.Q = 2251545890 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

theorem positive : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)
end R20

end OppermannP2.HalfGreaves.FullExact.Family9216
