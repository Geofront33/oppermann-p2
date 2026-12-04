import OppermannP2.HalfGreavesFamily9216Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open Reduced (Y Z lowPart joinLow highAcc joinHigh markWord)

namespace R19
def row := firstFamilyRow ⟨18,by decide⟩
noncomputable def rowCost := boundCost bounds ⟨18,by decide⟩

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1280 0 64 = 28331655885 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1280 0 64 = 28331655885 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1280 64 64 = 26839350781 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1280 0 128 = 55171006666 :=
  @joinLow rowCost 1280 0 64 64 28331655885 26839350781 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1280 128 64 = 24491400402 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1280 0 192 = 79662407068 :=
  @joinLow rowCost 1280 0 128 64 55171006666 24491400402 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1280 192 64 = 22108805718 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1280 0 256 = 101771212786 :=
  @joinLow rowCost 1280 0 192 64 79662407068 22108805718 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1280 256 64 = 20154055574 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1280 0 320 = 121925268360 :=
  @joinLow rowCost 1280 0 256 64 101771212786 20154055574 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1280 320 64 = 18771224542 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1280 0 384 = 140696492902 :=
  @joinLow rowCost 1280 0 320 64 121925268360 18771224542 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1280 384 64 = 17408452479 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1280 0 448 = 158104945381 :=
  @joinLow rowCost 1280 0 384 64 140696492902 17408452479 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1280 448 64 = 16429800274 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1280 0 512 = 174534745655 :=
  @joinLow rowCost 1280 0 448 64 158104945381 16429800274 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1280 512 64 = 15111552765 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1280 0 576 = 189646298420 :=
  @joinLow rowCost 1280 0 512 64 174534745655 15111552765 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1280 576 64 = 14008547615 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1280 0 640 = 203654846035 :=
  @joinLow rowCost 1280 0 576 64 189646298420 14008547615 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1280 640 64 = 13274393289 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1280 0 704 = 216929239324 :=
  @joinLow rowCost 1280 0 640 64 203654846035 13274393289 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1280 704 64 = 12452736421 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1280 0 768 = 229381975745 :=
  @joinLow rowCost 1280 0 704 64 216929239324 12452736421 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1280 768 64 = 11787354125 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1280 0 832 = 241169329870 :=
  @joinLow rowCost 1280 0 768 64 229381975745 11787354125 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1280 832 64 = 11118367992 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1280 0 896 = 252287697862 :=
  @joinLow rowCost 1280 0 832 64 241169329870 11118367992 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1280 896 64 = 10579796441 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1280 0 960 = 262867494303 :=
  @joinLow rowCost 1280 0 896 64 252287697862 10579796441 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1280 960 64 = 10223315481 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1280 0 1024 = 273090809784 :=
  @joinLow rowCost 1280 0 960 64 262867494303 10223315481 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1280 1024 64 = 9900091492 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1280 0 1088 = 282990901276 :=
  @joinLow rowCost 1280 0 1024 64 273090809784 9900091492 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1280 1088 64 = 9570990301 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1280 0 1152 = 292561891577 :=
  @joinLow rowCost 1280 0 1088 64 282990901276 9570990301 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1280 1152 64 = 9248415932 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1280 0 1216 = 301810307509 :=
  @joinLow rowCost 1280 0 1152 64 292561891577 9248415932 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1280 1216 64 = 8962838572 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1280 0 1280 = 310773146081 :=
  @joinLow rowCost 1280 0 1216 64 301810307509 8962838572 throughLow1216 low1216

set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1280 1280 64 = 8698420124 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1280 0 1344 = 319471566205 :=
  @joinLow rowCost 1280 0 1280 64 310773146081 8698420124 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1280 1344 64 = 8428666730 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1280 0 1408 = 327900232935 :=
  @joinLow rowCost 1280 0 1344 64 319471566205 8428666730 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1280 1408 64 = 8180962550 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1280 0 1472 = 336081195485 :=
  @joinLow rowCost 1280 0 1408 64 327900232935 8180962550 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1280 1472 64 = 7948703109 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1280 0 1536 = 344029898594 :=
  @joinLow rowCost 1280 0 1472 64 336081195485 7948703109 throughLow1472 low1472


set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (0, 0) = (123801508819, 1290517884) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 128 (0,0) = (123801508819, 1290517884) :=
  high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (123801508819, 1290517884) = (131411438064, 3124114181) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 256 (0,0) = (131411438064, 3124114181) :=
  @joinHigh rowCost 6272 128 128 (0,0) (123801508819, 1290517884) (131411438064, 3124114181) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (131411438064, 3124114181) = (144344304724, 5116225787) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 384 (0,0) = (144344304724, 5116225787) :=
  @joinHigh rowCost 6144 128 256 (0,0) (131411438064, 3124114181) (144344304724, 5116225787) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (144344304724, 5116225787) = (168609193204, 7394022767) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 512 (0,0) = (168609193204, 7394022767) :=
  @joinHigh rowCost 6016 128 384 (0,0) (144344304724, 5116225787) (168609193204, 7394022767) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (168609193204, 7394022767) = (180891274084, 10019657537) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 640 (0,0) = (180891274084, 10019657537) :=
  @joinHigh rowCost 5888 128 512 (0,0) (168609193204, 7394022767) (180891274084, 10019657537) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (180891274084, 10019657537) = (195308190756, 12830191021) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 768 (0,0) = (195308190756, 12830191021) :=
  @joinHigh rowCost 5760 128 640 (0,0) (180891274084, 10019657537) (195308190756, 12830191021) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (195308190756, 12830191021) = (202308917300, 15813176727) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 896 (0,0) = (202308917300, 15813176727) :=
  @joinHigh rowCost 5632 128 768 (0,0) (195308190756, 12830191021) (202308917300, 15813176727) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (202308917300, 15813176727) = (211952799429, 19002395276) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1024 (0,0) = (211952799429, 19002395276) :=
  @joinHigh rowCost 5504 128 896 (0,0) (202308917300, 15813176727) (211952799429, 19002395276) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (211952799429, 19002395276) = (217487846229, 22335136589) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1152 (0,0) = (217487846229, 22335136589) :=
  @joinHigh rowCost 5376 128 1024 (0,0) (211952799429, 19002395276) (217487846229, 22335136589) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (217487846229, 22335136589) = (222880478432, 25810016308) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1280 (0,0) = (222880478432, 25810016308) :=
  @joinHigh rowCost 5248 128 1152 (0,0) (217487846229, 22335136589) (222880478432, 25810016308) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (222880478432, 25810016308) = (230102630980, 29445736789) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1408 (0,0) = (230102630980, 29445736789) :=
  @joinHigh rowCost 5120 128 1280 (0,0) (222880478432, 25810016308) (230102630980, 29445736789) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (230102630980, 29445736789) = (236459622839, 33250768663) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1536 (0,0) = (236459622839, 33250768663) :=
  @joinHigh rowCost 4992 128 1408 (0,0) (230102630980, 29445736789) (236459622839, 33250768663) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (236459622839, 33250768663) = (242039507614, 37217200969) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1664 (0,0) = (242039507614, 37217200969) :=
  @joinHigh rowCost 4864 128 1536 (0,0) (236459622839, 33250768663) (242039507614, 37217200969) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (242039507614, 37217200969) = (247426397355, 41343991163) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1792 (0,0) = (247426397355, 41343991163) :=
  @joinHigh rowCost 4736 128 1664 (0,0) (242039507614, 37217200969) (247426397355, 41343991163) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (247426397355, 41343991163) = (251978020658, 45622396636) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1920 (0,0) = (251978020658, 45622396636) :=
  @joinHigh rowCost 4608 128 1792 (0,0) (247426397355, 41343991163) (251978020658, 45622396636) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (251978020658, 45622396636) = (256204578407, 50052510317) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2048 (0,0) = (256204578407, 50052510317) :=
  @joinHigh rowCost 4480 128 1920 (0,0) (251978020658, 45622396636) (256204578407, 50052510317) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (256204578407, 50052510317) = (259990544120, 54629848589) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2176 (0,0) = (259990544120, 54629848589) :=
  @joinHigh rowCost 4352 128 2048 (0,0) (256204578407, 50052510317) (259990544120, 54629848589) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (259990544120, 54629848589) = (263439919950, 59354263641) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2304 (0,0) = (263439919950, 59354263641) :=
  @joinHigh rowCost 4224 128 2176 (0,0) (259990544120, 54629848589) (263439919950, 59354263641) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (263439919950, 59354263641) = (266613895583, 64225413472) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2432 (0,0) = (266613895583, 64225413472) :=
  @joinHigh rowCost 4096 128 2304 (0,0) (263439919950, 59354263641) (266613895583, 64225413472) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (266613895583, 64225413472) = (269473363208, 69243245731) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2560 (0,0) = (269473363208, 69243245731) :=
  @joinHigh rowCost 3968 128 2432 (0,0) (266613895583, 64225413472) (269473363208, 69243245731) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (269473363208, 69243245731) = (272116236534, 74408442212) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2688 (0,0) = (272116236534, 74408442212) :=
  @joinHigh rowCost 3840 128 2560 (0,0) (269473363208, 69243245731) (272116236534, 74408442212) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (272116236534, 74408442212) = (274544785908, 79722680706) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2816 (0,0) = (274544785908, 79722680706) :=
  @joinHigh rowCost 3712 128 2688 (0,0) (272116236534, 74408442212) (274544785908, 79722680706) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (274544785908, 79722680706) = (276850122417, 85188680116) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2944 (0,0) = (276850122417, 85188680116) :=
  @joinHigh rowCost 3584 128 2816 (0,0) (274544785908, 79722680706) (276850122417, 85188680116) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (276850122417, 85188680116) = (279020002782, 90809758527) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3072 (0,0) = (279020002782, 90809758527) :=
  @joinHigh rowCost 3456 128 2944 (0,0) (276850122417, 85188680116) (279020002782, 90809758527) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (279020002782, 90809758527) = (281154270050, 96590715579) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3200 (0,0) = (281154270050, 96590715579) :=
  @joinHigh rowCost 3328 128 3072 (0,0) (279020002782, 90809758527) (281154270050, 96590715579) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (281154270050, 96590715579) = (283440408249, 102540615251) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3328 (0,0) = (283440408249, 102540615251) :=
  @joinHigh rowCost 3200 128 3200 (0,0) (281154270050, 96590715579) (283440408249, 102540615251) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (283440408249, 102540615251) = (285801151762, 108668976094) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3456 (0,0) = (285801151762, 108668976094) :=
  @joinHigh rowCost 3072 128 3328 (0,0) (283440408249, 102540615251) (285801151762, 108668976094) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (285801151762, 108668976094) = (288208062363, 114984076581) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3584 (0,0) = (288208062363, 114984076581) :=
  @joinHigh rowCost 2944 128 3456 (0,0) (285801151762, 108668976094) (288208062363, 114984076581) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (288208062363, 114984076581) = (290532411839, 121493948413) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3712 (0,0) = (290532411839, 121493948413) :=
  @joinHigh rowCost 2816 128 3584 (0,0) (288208062363, 114984076581) (290532411839, 121493948413) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (290532411839, 121493948413) = (292838241076, 128207264823) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3840 (0,0) = (292838241076, 128207264823) :=
  @joinHigh rowCost 2688 128 3712 (0,0) (290532411839, 121493948413) (292838241076, 128207264823) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (292838241076, 128207264823) = (295127827661, 135132458206) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3968 (0,0) = (295127827661, 135132458206) :=
  @joinHigh rowCost 2560 128 3840 (0,0) (292838241076, 128207264823) (295127827661, 135132458206) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (295127827661, 135132458206) = (297330101097, 142278239573) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4096 (0,0) = (297330101097, 142278239573) :=
  @joinHigh rowCost 2432 128 3968 (0,0) (295127827661, 135132458206) (297330101097, 142278239573) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (297330101097, 142278239573) = (299461545735, 149654007772) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4224 (0,0) = (299461545735, 149654007772) :=
  @joinHigh rowCost 2304 128 4096 (0,0) (297330101097, 142278239573) (299461545735, 149654007772) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (299461545735, 149654007772) = (301559805037, 157270003915) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4352 (0,0) = (301559805037, 157270003915) :=
  @joinHigh rowCost 2176 128 4224 (0,0) (299461545735, 149654007772) (301559805037, 157270003915) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (301559805037, 157270003915) = (303573345909, 165136810909) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4480 (0,0) = (303573345909, 165136810909) :=
  @joinHigh rowCost 2048 128 4352 (0,0) (301559805037, 157270003915) (303573345909, 165136810909) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (303573345909, 165136810909) = (305512787231, 173266085579) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4608 (0,0) = (305512787231, 173266085579) :=
  @joinHigh rowCost 1920 128 4480 (0,0) (303573345909, 165136810909) (305512787231, 173266085579) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (305512787231, 173266085579) = (307420409535, 181670645784) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4736 (0,0) = (307420409535, 181670645784) :=
  @joinHigh rowCost 1792 128 4608 (0,0) (305512787231, 173266085579) (307420409535, 181670645784) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (307420409535, 181670645784) = (309241398018, 190364127599) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4864 (0,0) = (309241398018, 190364127599) :=
  @joinHigh rowCost 1664 128 4736 (0,0) (307420409535, 181670645784) (309241398018, 190364127599) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (309241398018, 190364127599) = (311006702387, 199361696395) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4992 (0,0) = (311006702387, 199361696395) :=
  @joinHigh rowCost 1536 128 4864 (0,0) (309241398018, 190364127599) (311006702387, 199361696395) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (311006702387, 199361696395) = (312741867247, 208679764929) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 5120 (0,0) = (312741867247, 208679764929) :=
  @joinHigh rowCost 1408 128 4992 (0,0) (311006702387, 199361696395) (312741867247, 208679764929) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (312741867247, 208679764929) = (314382428003, 218336164876) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 5248 (0,0) = (314382428003, 218336164876) :=
  @joinHigh rowCost 1280 128 5120 (0,0) (312741867247, 208679764929) (314382428003, 218336164876) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (314382428003, 218336164876) = (316044634158, 228351425803) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 5376 (0,0) = (316044634158, 228351425803) :=
  @joinHigh rowCost 1152 128 5248 (0,0) (314382428003, 218336164876) (316044634158, 228351425803) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (316044634158, 228351425803) = (318053163752, 238756164592) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 5504 (0,0) = (318053163752, 238756164592) :=
  @joinHigh rowCost 1024 128 5376 (0,0) (316044634158, 228351425803) (318053163752, 238756164592) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (318053163752, 238756164592) = (320418126454, 249589540100) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 5632 (0,0) = (320418126454, 249589540100) :=
  @joinHigh rowCost 896 128 5504 (0,0) (318053163752, 238756164592) (320418126454, 249589540100) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (320418126454, 249589540100) = (323094592675, 260893142487) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 5760 (0,0) = (323094592675, 260893142487) :=
  @joinHigh rowCost 768 128 5632 (0,0) (320418126454, 249589540100) (323094592675, 260893142487) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (323094592675, 260893142487) = (326050723186, 272711755124) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 5888 (0,0) = (326050723186, 272711755124) :=
  @joinHigh rowCost 640 128 5760 (0,0) (323094592675, 260893142487) (326050723186, 272711755124) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (326050723186, 272711755124) = (329261008014, 285094211941) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6016 (0,0) = (329261008014, 285094211941) :=
  @joinHigh rowCost 512 128 5888 (0,0) (326050723186, 272711755124) (329261008014, 285094211941) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (329261008014, 285094211941) = (332702282359, 298094152457) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6144 (0,0) = (332702282359, 298094152457) :=
  @joinHigh rowCost 384 128 6016 (0,0) (329261008014, 285094211941) (332702282359, 298094152457) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (332702282359, 298094152457) = (336354382204, 311770920729) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6272 (0,0) = (336354382204, 311770920729) :=
  @joinHigh rowCost 256 128 6144 (0,0) (332702282359, 298094152457) (336354382204, 311770920729) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (336354382204, 311770920729) = (340198513699, 326190621543) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6400 (0,0) = (340198513699, 326190621543) :=
  @joinHigh rowCost 128 128 6272 (0,0) (336354382204, 311770920729) (340198513699, 326190621543) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (340198513699, 326190621543) = (344217945186, 341427403370) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6528 (0,0) = (344217945186, 341427403370) :=
  @joinHigh rowCost 0 128 6400 (0,0) (340198513699, 326190621543) (344217945186, 341427403370) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 709368518965 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 685496664058 :=
  (markWord rowCost (Z row) (Y row) throughLow1536 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 597073359 := by decide +kernel

theorem net_word : ((709368518965*(Y row-256)/Y row:ℕ):ℤ) - 685496664058 -
    squareWords row.lo row.hi row.bits Grid.Q = 3840027603 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

theorem positive : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)
end R19

end OppermannP2.HalfGreaves.FullExact.Family9216
