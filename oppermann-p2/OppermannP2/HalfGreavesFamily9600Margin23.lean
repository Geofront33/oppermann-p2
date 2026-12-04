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

namespace R23

abbrev index : Fin 16 := ⟨2, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19814739875 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19814739875 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18450158081 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38264897956 :=
  @joinLow rowCost 1536 0 64 64 19814739875 18450158081 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17104451952 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55369349908 :=
  @joinLow rowCost 1536 0 128 64 38264897956 17104451952 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16134851559 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 71504201467 :=
  @joinLow rowCost 1536 0 192 64 55369349908 16134851559 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14830283165 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86334484632 :=
  @joinLow rowCost 1536 0 256 64 71504201467 14830283165 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13736148896 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100070633528 :=
  @joinLow rowCost 1536 0 320 64 86334484632 13736148896 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13002789963 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 113073423491 :=
  @joinLow rowCost 1536 0 384 64 100070633528 13002789963 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12182745614 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 125256169105 :=
  @joinLow rowCost 1536 0 448 64 113073423491 12182745614 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11514988411 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 136771157516 :=
  @joinLow rowCost 1536 0 512 64 125256169105 11514988411 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10843182492 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 147614340008 :=
  @joinLow rowCost 1536 0 576 64 136771157516 10843182492 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10258050360 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 157872390368 :=
  @joinLow rowCost 1536 0 640 64 147614340008 10258050360 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9746643184 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 167619033552 :=
  @joinLow rowCost 1536 0 704 64 157872390368 9746643184 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9299090232 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 176918123784 :=
  @joinLow rowCost 1536 0 768 64 167619033552 9299090232 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8875278389 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 185793402173 :=
  @joinLow rowCost 1536 0 832 64 176918123784 8875278389 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8484775081 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 194278177254 :=
  @joinLow rowCost 1536 0 896 64 185793402173 8484775081 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8152979131 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 202431156385 :=
  @joinLow rowCost 1536 0 960 64 194278177254 8152979131 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7862786835 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 210293943220 :=
  @joinLow rowCost 1536 0 1024 64 202431156385 7862786835 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7588470041 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 217882413261 :=
  @joinLow rowCost 1536 0 1088 64 210293943220 7588470041 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7353278345 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225235691606 :=
  @joinLow rowCost 1536 0 1152 64 217882413261 7353278345 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7149893287 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232385584893 :=
  @joinLow rowCost 1536 0 1216 64 225235691606 7149893287 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (0, 0) = (117370261608, 1159433715) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 128 (0,0) = (117370261608, 1159433715) :=
  high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (117370261608, 1159433715) = (124584869853, 2805671890) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 256 (0,0) = (124584869853, 2805671890) :=
  @joinHigh rowCost 6784 128 128 (0,0) (117370261608, 1159433715) (124584869853, 2805671890) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (124584869853, 2805671890) = (136845899284, 4592877766) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 384 (0,0) = (136845899284, 4592877766) :=
  @joinHigh rowCost 6656 128 256 (0,0) (124584869853, 2805671890) (136845899284, 4592877766) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (136845899284, 4592877766) = (159850274076, 6634794618) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 512 (0,0) = (159850274076, 6634794618) :=
  @joinHigh rowCost 6528 128 384 (0,0) (136845899284, 4592877766) (159850274076, 6634794618) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (159850274076, 6634794618) = (171494324781, 8986679477) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 640 (0,0) = (171494324781, 8986679477) :=
  @joinHigh rowCost 6400 128 512 (0,0) (159850274076, 6634794618) (171494324781, 8986679477) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (171494324781, 8986679477) = (185162310716, 11502119110) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 768 (0,0) = (185162310716, 11502119110) :=
  @joinHigh rowCost 6272 128 640 (0,0) (171494324781, 8986679477) (185162310716, 11502119110) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (185162310716, 11502119110) = (191799363155, 14169666329) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 896 (0,0) = (191799363155, 14169666329) :=
  @joinHigh rowCost 6144 128 768 (0,0) (185162310716, 11502119110) (191799363155, 14169666329) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (191799363155, 14169666329) = (200942264394, 17019171641) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1024 (0,0) = (200942264394, 17019171641) :=
  @joinHigh rowCost 6016 128 896 (0,0) (191799363155, 14169666329) (200942264394, 17019171641) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (200942264394, 17019171641) = (206189776295, 19994256206) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1152 (0,0) = (206189776295, 19994256206) :=
  @joinHigh rowCost 5888 128 1024 (0,0) (200942264394, 17019171641) (206189776295, 19994256206) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (206189776295, 19994256206) = (211302271761, 23093377034) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1280 (0,0) = (211302271761, 23093377034) :=
  @joinHigh rowCost 5760 128 1152 (0,0) (206189776295, 19994256206) (211302271761, 23093377034) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (211302271761, 23093377034) = (218149247553, 26332870775) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1408 (0,0) = (218149247553, 26332870775) :=
  @joinHigh rowCost 5632 128 1280 (0,0) (211302271761, 23093377034) (218149247553, 26332870775) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (218149247553, 26332870775) = (224176006068, 29719911825) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1536 (0,0) = (224176006068, 29719911825) :=
  @joinHigh rowCost 5504 128 1408 (0,0) (218149247553, 26332870775) (224176006068, 29719911825) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (224176006068, 29719911825) = (229466026699, 33247063304) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1664 (0,0) = (229466026699, 33247063304) :=
  @joinHigh rowCost 5376 128 1536 (0,0) (224176006068, 29719911825) (229466026699, 33247063304) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (229466026699, 33247063304) = (234573078012, 36912991565) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1792 (0,0) = (234573078012, 36912991565) :=
  @joinHigh rowCost 5248 128 1664 (0,0) (229466026699, 33247063304) (234573078012, 36912991565) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (234573078012, 36912991565) = (238888253351, 40709514942) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1920 (0,0) = (238888253351, 40709514942) :=
  @joinHigh rowCost 5120 128 1792 (0,0) (234573078012, 36912991565) (238888253351, 40709514942) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (238888253351, 40709514942) = (242895249658, 44636288200) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2048 (0,0) = (242895249658, 44636288200) :=
  @joinHigh rowCost 4992 128 1920 (0,0) (238888253351, 40709514942) (242895249658, 44636288200) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (242895249658, 44636288200) = (246484541828, 48688892542) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2176 (0,0) = (246484541828, 48688892542) :=
  @joinHigh rowCost 4864 128 2048 (0,0) (242895249658, 44636288200) (246484541828, 48688892542) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (246484541828, 48688892542) = (249754729303, 52866735224) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2304 (0,0) = (249754729303, 52866735224) :=
  @joinHigh rowCost 4736 128 2176 (0,0) (246484541828, 48688892542) (249754729303, 52866735224) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (249754729303, 52866735224) = (252763823085, 57169028538) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2432 (0,0) = (252763823085, 57169028538) :=
  @joinHigh rowCost 4608 128 2304 (0,0) (249754729303, 52866735224) (252763823085, 57169028538) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (252763823085, 57169028538) = (255474746938, 61595216424) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2560 (0,0) = (255474746938, 61595216424) :=
  @joinHigh rowCost 4480 128 2432 (0,0) (252763823085, 57169028538) (255474746938, 61595216424) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (255474746938, 61595216424) = (257980328142, 66145362223) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2688 (0,0) = (257980328142, 66145362223) :=
  @joinHigh rowCost 4352 128 2560 (0,0) (255474746938, 61595216424) (257980328142, 66145362223) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (257980328142, 66145362223) = (260282719108, 70820374276) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2816 (0,0) = (260282719108, 70820374276) :=
  @joinHigh rowCost 4224 128 2688 (0,0) (257980328142, 66145362223) (260282719108, 70820374276) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (260282719108, 70820374276) = (262468297875, 75622037649) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2944 (0,0) = (262468297875, 75622037649) :=
  @joinHigh rowCost 4096 128 2816 (0,0) (260282719108, 70820374276) (262468297875, 75622037649) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (262468297875, 75622037649) = (264525457183, 80552618757) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3072 (0,0) = (264525457183, 80552618757) :=
  @joinHigh rowCost 3968 128 2944 (0,0) (262468297875, 75622037649) (264525457183, 80552618757) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (264525457183, 80552618757) = (266491756993, 85615357237) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3200 (0,0) = (266491756993, 85615357237) :=
  @joinHigh rowCost 3840 128 3072 (0,0) (264525457183, 80552618757) (266491756993, 85615357237) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (266491756993, 85615357237) = (268368199563, 90813466052) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3328 (0,0) = (268368199563, 90813466052) :=
  @joinHigh rowCost 3712 128 3200 (0,0) (266491756993, 85615357237) (268368199563, 90813466052) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (268368199563, 90813466052) = (270161341365, 96150740708) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3456 (0,0) = (270161341365, 96150740708) :=
  @joinHigh rowCost 3584 128 3328 (0,0) (268368199563, 90813466052) (270161341365, 96150740708) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (270161341365, 96150740708) = (271873863976, 101630949396) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3584 (0,0) = (271873863976, 101630949396) :=
  @joinHigh rowCost 3456 128 3456 (0,0) (270161341365, 96150740708) (271873863976, 101630949396) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (271873863976, 101630949396) = (273507415324, 107258492047) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3712 (0,0) = (273507415324, 107258492047) :=
  @joinHigh rowCost 3328 128 3584 (0,0) (271873863976, 101630949396) (273507415324, 107258492047) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (273507415324, 107258492047) = (275069339254, 113037954074) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3840 (0,0) = (275069339254, 113037954074) :=
  @joinHigh rowCost 3200 128 3712 (0,0) (273507415324, 107258492047) (275069339254, 113037954074) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (275069339254, 113037954074) = (276626527292, 118974878065) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3968 (0,0) = (276626527292, 118974878065) :=
  @joinHigh rowCost 3072 128 3840 (0,0) (275069339254, 113037954074) (276626527292, 118974878065) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (276626527292, 118974878065) = (278298380293, 125078119475) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4096 (0,0) = (278298380293, 125078119475) :=
  @joinHigh rowCost 2944 128 3968 (0,0) (276626527292, 118974878065) (278298380293, 125078119475) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (278298380293, 125078119475) = (279940682591, 131355711966) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4224 (0,0) = (279940682591, 131355711966) :=
  @joinHigh rowCost 2816 128 4096 (0,0) (278298380293, 125078119475) (279940682591, 131355711966) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (279940682591, 131355711966) = (281609156146, 137816249444) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4352 (0,0) = (281609156146, 137816249444) :=
  @joinHigh rowCost 2688 128 4224 (0,0) (279940682591, 131355711966) (281609156146, 137816249444) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (281609156146, 137816249444) = (283290159404, 144468093595) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4480 (0,0) = (283290159404, 144468093595) :=
  @joinHigh rowCost 2560 128 4352 (0,0) (281609156146, 137816249444) (283290159404, 144468093595) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (283290159404, 144468093595) = (284929909517, 151320047076) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4608 (0,0) = (284929909517, 151320047076) :=
  @joinHigh rowCost 2432 128 4480 (0,0) (283290159404, 144468093595) (284929909517, 151320047076) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (284929909517, 151320047076) = (286539142234, 158381444571) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4736 (0,0) = (286539142234, 158381444571) :=
  @joinHigh rowCost 2304 128 4608 (0,0) (284929909517, 151320047076) (286539142234, 158381444571) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (286539142234, 158381444571) = (288142959378, 165662282505) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4864 (0,0) = (288142959378, 165662282505) :=
  @joinHigh rowCost 2176 128 4736 (0,0) (286539142234, 158381444571) (288142959378, 165662282505) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (288142959378, 165662282505) = (289702031150, 173173107312) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4992 (0,0) = (289702031150, 173173107312) :=
  @joinHigh rowCost 2048 128 4864 (0,0) (288142959378, 165662282505) (289702031150, 173173107312) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (289702031150, 173173107312) = (291219739480, 180925278255) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 5120 (0,0) = (291219739480, 180925278255) :=
  @joinHigh rowCost 1920 128 4992 (0,0) (289702031150, 173173107312) (291219739480, 180925278255) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (291219739480, 180925278255) = (292725458261, 188931238300) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 5248 (0,0) = (292725458261, 188931238300) :=
  @joinHigh rowCost 1792 128 5120 (0,0) (291219739480, 180925278255) (292725458261, 188931238300) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (292725458261, 188931238300) = (294181646420, 197204227692) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 5376 (0,0) = (294181646420, 197204227692) :=
  @joinHigh rowCost 1664 128 5248 (0,0) (292725458261, 188931238300) (294181646420, 197204227692) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (294181646420, 197204227692) = (295601145142, 205758801100) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 5504 (0,0) = (295601145142, 205758801100) :=
  @joinHigh rowCost 1536 128 5376 (0,0) (294181646420, 197204227692) (295601145142, 205758801100) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (295601145142, 205758801100) = (297007393418, 214610776418) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 5632 (0,0) = (297007393418, 214610776418) :=
  @joinHigh rowCost 1408 128 5504 (0,0) (295601145142, 205758801100) (297007393418, 214610776418) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (297007393418, 214610776418) = (298357016780, 223777337342) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 5760 (0,0) = (298357016780, 223777337342) :=
  @joinHigh rowCost 1280 128 5632 (0,0) (297007393418, 214610776418) (298357016780, 223777337342) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (298357016780, 223777337342) = (299682495642, 233277584578) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 5888 (0,0) = (299682495642, 233277584578) :=
  @joinHigh rowCost 1152 128 5760 (0,0) (298357016780, 223777337342) (299682495642, 233277584578) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (299682495642, 233277584578) = (300992177571, 243132301787) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6016 (0,0) = (300992177571, 243132301787) :=
  @joinHigh rowCost 1024 128 5888 (0,0) (299682495642, 233277584578) (300992177571, 243132301787) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (300992177571, 243132301787) = (302240328149, 253364290313) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6144 (0,0) = (302240328149, 253364290313) :=
  @joinHigh rowCost 896 128 6016 (0,0) (300992177571, 243132301787) (302240328149, 253364290313) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (302240328149, 253364290313) = (303476670433, 263999205793) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6272 (0,0) = (303476670433, 263999205793) :=
  @joinHigh rowCost 768 128 6144 (0,0) (302240328149, 253364290313) (303476670433, 263999205793) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (303476670433, 263999205793) = (304683535012, 275065104151) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6400 (0,0) = (304683535012, 275065104151) :=
  @joinHigh rowCost 640 128 6272 (0,0) (303476670433, 263999205793) (304683535012, 275065104151) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (304683535012, 275065104151) = (305849159966, 286593400566) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6528 (0,0) = (305849159966, 286593400566) :=
  @joinHigh rowCost 512 128 6400 (0,0) (304683535012, 275065104151) (305849159966, 286593400566) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (305849159966, 286593400566) = (307003503395, 298619385318) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6656 (0,0) = (307003503395, 298619385318) :=
  @joinHigh rowCost 384 128 6528 (0,0) (305849159966, 286593400566) (307003503395, 298619385318) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (307003503395, 298619385318) = (308114979322, 311182411179) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6784 (0,0) = (308114979322, 311182411179) :=
  @joinHigh rowCost 256 128 6656 (0,0) (307003503395, 298619385318) (308114979322, 311182411179) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (308114979322, 311182411179) = (309204654257, 324327200624) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6912 (0,0) = (309204654257, 324327200624) :=
  @joinHigh rowCost 128 128 6784 (0,0) (308114979322, 311182411179) (309204654257, 324327200624) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (309204654257, 324327200624) = (310278369688, 338104282662) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7040 (0,0) = (310278369688, 338104282662) :=
  @joinHigh rowCost 0 128 6912 (0,0) (309204654257, 324327200624) (310278369688, 338104282662) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592462625639 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 570525348582 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 140360608 := by decide +kernel

theorem net_word : ((592462625639*(Y row-256)/Y row:ℕ):ℤ) - 570525348582 -
    squareWords row.lo row.hi row.bits Grid.Q = 6408276822 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 260) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^77-1 ≤ n) (upper : n ≤ 2^78-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=77) (upper:=78)
    (by omega : 2^77 ≤ n+1) (by omega : n+1 ≤ 2^78)
  have fit : packetCount (profile4096.row index) ≤ 260 := by decide
  exact @row_from_prefix theta root index 260 checked fit positive n score

end R23

end OppermannP2.HalfGreaves.CachedProfile.Family9600
