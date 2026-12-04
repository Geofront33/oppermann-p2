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

namespace R27

abbrev index : Fin 16 := ⟨6, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19993964716 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19993964716 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18616565574 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38610530290 :=
  @joinLow rowCost 1536 0 64 64 19993964716 18616565574 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17257157088 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55867687378 :=
  @joinLow rowCost 1536 0 128 64 38610530290 17257157088 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16275840598 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72143527976 :=
  @joinLow rowCost 1536 0 192 64 55867687378 16275840598 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14954947233 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87098475209 :=
  @joinLow rowCost 1536 0 256 64 72143527976 14954947233 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13844671442 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100943146651 :=
  @joinLow rowCost 1536 0 320 64 87098475209 13844671442 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13096363097 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114039509748 :=
  @joinLow rowCost 1536 0 384 64 100943146651 13096363097 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12259108054 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 126298617802 :=
  @joinLow rowCost 1536 0 448 64 114039509748 12259108054 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11573795939 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 137872413741 :=
  @joinLow rowCost 1536 0 512 64 126298617802 11573795939 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10883233204 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 148755646945 :=
  @joinLow rowCost 1536 0 576 64 137872413741 10883233204 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10278756371 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 159034403316 :=
  @joinLow rowCost 1536 0 640 64 148755646945 10278756371 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9747296842 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 168781700158 :=
  @joinLow rowCost 1536 0 704 64 159034403316 9747296842 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9278858582 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 178060558740 :=
  @joinLow rowCost 1536 0 768 64 168781700158 9278858582 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8833373389 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 186893932129 :=
  @joinLow rowCost 1536 0 832 64 178060558740 8833373389 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8420493228 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 195314425357 :=
  @joinLow rowCost 1536 0 896 64 186893932129 8420493228 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8065364686 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 203379790043 :=
  @joinLow rowCost 1536 0 960 64 195314425357 8065364686 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7750791414 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 211130581457 :=
  @joinLow rowCost 1536 0 1024 64 203379790043 7750791414 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7451325878 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 218581907335 :=
  @joinLow rowCost 1536 0 1088 64 211130581457 7451325878 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7189803944 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225771711279 :=
  @joinLow rowCost 1536 0 1152 64 218581907335 7189803944 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6958801620 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232730512899 :=
  @joinLow rowCost 1536 0 1216 64 225771711279 6958801620 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (0, 0) = (111574199306, 1047352980) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 128 (0,0) = (111574199306, 1047352980) :=
  high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (111574199306, 1047352980) = (118432530601, 2533549303) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 256 (0,0) = (118432530601, 2533549303) :=
  @joinHigh rowCost 7296 128 128 (0,0) (111574199306, 1047352980) (118432530601, 2533549303) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (118432530601, 2533549303) = (130088077097, 4145914052) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 384 (0,0) = (130088077097, 4145914052) :=
  @joinHigh rowCost 7168 128 256 (0,0) (118432530601, 2533549303) (130088077097, 4145914052) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (130088077097, 4145914052) = (151956433381, 5986785887) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 512 (0,0) = (151956433381, 5986785887) :=
  @joinHigh rowCost 7040 128 384 (0,0) (130088077097, 4145914052) (151956433381, 5986785887) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (151956433381, 5986785887) = (163025469236, 8105613988) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 640 (0,0) = (163025469236, 8105613988) :=
  @joinHigh rowCost 6912 128 512 (0,0) (151956433381, 5986785887) (163025469236, 8105613988) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (163025469236, 8105613988) = (176018492903, 10370125378) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 768 (0,0) = (176018492903, 10370125378) :=
  @joinHigh rowCost 6784 128 640 (0,0) (163025469236, 8105613988) (176018492903, 10370125378) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (176018492903, 10370125378) = (182327789666, 12769772552) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 896 (0,0) = (182327789666, 12769772552) :=
  @joinHigh rowCost 6656 128 768 (0,0) (176018492903, 10370125378) (182327789666, 12769772552) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (182327789666, 12769772552) = (191019189609, 15331126661) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1024 (0,0) = (191019189609, 15331126661) :=
  @joinHigh rowCost 6528 128 896 (0,0) (182327789666, 12769772552) (191019189609, 15331126661) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (191019189609, 15331126661) = (196007565120, 18003237457) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1152 (0,0) = (196007565120, 18003237457) :=
  @joinHigh rowCost 6400 128 1024 (0,0) (191019189609, 15331126661) (196007565120, 18003237457) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (196007565120, 18003237457) = (200867591674, 20784480994) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1280 (0,0) = (200867591674, 20784480994) :=
  @joinHigh rowCost 6272 128 1152 (0,0) (196007565120, 18003237457) (200867591674, 20784480994) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (200867591674, 20784480994) = (207376445205, 23689252819) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1408 (0,0) = (207376445205, 23689252819) :=
  @joinHigh rowCost 6144 128 1280 (0,0) (200867591674, 20784480994) (207376445205, 23689252819) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (207376445205, 23689252819) = (213105586015, 26723698513) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 1536 (0,0) = (213105586015, 26723698513) :=
  @joinHigh rowCost 6016 128 1408 (0,0) (207376445205, 23689252819) (213105586015, 26723698513) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (213105586015, 26723698513) = (218134371060, 29880852252) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 1664 (0,0) = (218134371060, 29880852252) :=
  @joinHigh rowCost 5888 128 1536 (0,0) (213105586015, 26723698513) (218134371060, 29880852252) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (218134371060, 29880852252) = (222989222308, 33159209937) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1792 (0,0) = (222989222308, 33159209937) :=
  @joinHigh rowCost 5760 128 1664 (0,0) (218134371060, 29880852252) (222989222308, 33159209937) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (222989222308, 33159209937) = (227091302568, 36551139658) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1920 (0,0) = (227091302568, 36551139658) :=
  @joinHigh rowCost 5632 128 1792 (0,0) (222989222308, 33159209937) (227091302568, 36551139658) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (227091302568, 36551139658) = (230900422515, 40056010268) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2048 (0,0) = (230900422515, 40056010268) :=
  @joinHigh rowCost 5504 128 1920 (0,0) (227091302568, 36551139658) (230900422515, 40056010268) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (230900422515, 40056010268) = (234312465688, 43669544222) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2176 (0,0) = (234312465688, 43669544222) :=
  @joinHigh rowCost 5376 128 2048 (0,0) (230900422515, 40056010268) (234312465688, 43669544222) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (234312465688, 43669544222) = (237421162424, 47390868536) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2304 (0,0) = (237421162424, 47390868536) :=
  @joinHigh rowCost 5248 128 2176 (0,0) (234312465688, 43669544222) (237421162424, 47390868536) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (237421162424, 47390868536) = (240281658982, 51218921719) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2432 (0,0) = (240281658982, 51218921719) :=
  @joinHigh rowCost 5120 128 2304 (0,0) (237421162424, 47390868536) (240281658982, 51218921719) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (240281658982, 51218921719) = (242858710052, 55152833186) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 2560 (0,0) = (242858710052, 55152833186) :=
  @joinHigh rowCost 4992 128 2432 (0,0) (240281658982, 51218921719) (242858710052, 55152833186) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (242858710052, 55152833186) = (245240558852, 59192264918) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 2688 (0,0) = (245240558852, 59192264918) :=
  @joinHigh rowCost 4864 128 2560 (0,0) (242858710052, 55152833186) (245240558852, 59192264918) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (245240558852, 59192264918) = (247429251498, 63337608353) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2816 (0,0) = (247429251498, 63337608353) :=
  @joinHigh rowCost 4736 128 2688 (0,0) (245240558852, 59192264918) (247429251498, 63337608353) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (247429251498, 63337608353) = (249506900450, 67590006914) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2944 (0,0) = (249506900450, 67590006914) :=
  @joinHigh rowCost 4608 128 2816 (0,0) (247429251498, 63337608353) (249506900450, 67590006914) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (249506900450, 67590006914) = (251462471643, 71951001062) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3072 (0,0) = (251462471643, 71951001062) :=
  @joinHigh rowCost 4480 128 2944 (0,0) (249506900450, 67590006914) (251462471643, 71951001062) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (251462471643, 71951001062) = (253331670228, 76422958258) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3200 (0,0) = (253331670228, 76422958258) :=
  @joinHigh rowCost 4352 128 3072 (0,0) (251462471643, 71951001062) (253331670228, 76422958258) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (253331670228, 76422958258) = (255115448967, 81008183953) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3328 (0,0) = (255115448967, 81008183953) :=
  @joinHigh rowCost 4224 128 3200 (0,0) (253331670228, 76422958258) (255115448967, 81008183953) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (255115448967, 81008183953) = (256820040557, 85709455506) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3456 (0,0) = (256820040557, 85709455506) :=
  @joinHigh rowCost 4096 128 3328 (0,0) (255115448967, 81008183953) (256820040557, 85709455506) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (256820040557, 85709455506) = (258447994151, 90529479611) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 3584 (0,0) = (258447994151, 90529479611) :=
  @joinHigh rowCost 3968 128 3456 (0,0) (256820040557, 85709455506) (258447994151, 90529479611) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (258447994151, 90529479611) = (260000876295, 95471467753) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 3712 (0,0) = (260000876295, 95471467753) :=
  @joinHigh rowCost 3840 128 3584 (0,0) (258447994151, 90529479611) (260000876295, 95471467753) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (260000876295, 95471467753) = (261485668180, 100538737441) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3840 (0,0) = (261485668180, 100538737441) :=
  @joinHigh rowCost 3712 128 3712 (0,0) (260000876295, 95471467753) (261485668180, 100538737441) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (261485668180, 100538737441) = (262965958043, 105735381874) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3968 (0,0) = (262965958043, 105735381874) :=
  @joinHigh rowCost 3584 128 3840 (0,0) (261485668180, 100538737441) (262965958043, 105735381874) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (262965958043, 105735381874) = (264555250402, 111068317792) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4096 (0,0) = (264555250402, 111068317792) :=
  @joinHigh rowCost 3456 128 3968 (0,0) (262965958043, 105735381874) (264555250402, 111068317792) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (264555250402, 111068317792) = (266116451352, 116543652671) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4224 (0,0) = (266116451352, 116543652671) :=
  @joinHigh rowCost 3328 128 4096 (0,0) (264555250402, 111068317792) (266116451352, 116543652671) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (266116451352, 116543652671) = (267702531152, 122167884888) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4352 (0,0) = (267702531152, 122167884888) :=
  @joinHigh rowCost 3200 128 4224 (0,0) (266116451352, 116543652671) (267702531152, 122167884888) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (267702531152, 122167884888) = (269300521902, 127947203159) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4480 (0,0) = (269300521902, 127947203159) :=
  @joinHigh rowCost 3072 128 4352 (0,0) (267702531152, 122167884888) (269300521902, 127947203159) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (269300521902, 127947203159) = (270859296702, 133888062488) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 4608 (0,0) = (270859296702, 133888062488) :=
  @joinHigh rowCost 2944 128 4480 (0,0) (269300521902, 127947203159) (270859296702, 133888062488) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (270859296702, 133888062488) = (272389061136, 139997249196) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 4736 (0,0) = (272389061136, 139997249196) :=
  @joinHigh rowCost 2816 128 4608 (0,0) (270859296702, 133888062488) (272389061136, 139997249196) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (272389061136, 139997249196) = (273913677434, 146281976726) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4864 (0,0) = (273913677434, 146281976726) :=
  @joinHigh rowCost 2688 128 4736 (0,0) (272389061136, 139997249196) (273913677434, 146281976726) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (273913677434, 146281976726) = (275395758007, 152749770480) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4992 (0,0) = (275395758007, 152749770480) :=
  @joinHigh rowCost 2560 128 4864 (0,0) (273913677434, 146281976726) (275395758007, 152749770480) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (275395758007, 152749770480) = (276838517778, 159408673300) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 5120 (0,0) = (276838517778, 159408673300) :=
  @joinHigh rowCost 2432 128 4992 (0,0) (275395758007, 152749770480) (276838517778, 159408673300) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (276838517778, 159408673300) = (278269880075, 166267452224) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 5248 (0,0) = (278269880075, 166267452224) :=
  @joinHigh rowCost 2304 128 5120 (0,0) (276838517778, 159408673300) (278269880075, 166267452224) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (278269880075, 166267452224) = (279654157708, 173335322785) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 5376 (0,0) = (279654157708, 173335322785) :=
  @joinHigh rowCost 2176 128 5248 (0,0) (278269880075, 166267452224) (279654157708, 173335322785) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (279654157708, 173335322785) = (281003557728, 180622357456) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 5504 (0,0) = (281003557728, 180622357456) :=
  @joinHigh rowCost 2048 128 5376 (0,0) (279654157708, 173335322785) (281003557728, 180622357456) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (281003557728, 180622357456) = (282340361644, 188139400113) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 5632 (0,0) = (282340361644, 188139400113) :=
  @joinHigh rowCost 1920 128 5504 (0,0) (281003557728, 180622357456) (282340361644, 188139400113) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (282340361644, 188139400113) = (283623336939, 195898105992) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 5760 (0,0) = (283623336939, 195898105992) :=
  @joinHigh rowCost 1792 128 5632 (0,0) (282340361644, 188139400113) (283623336939, 195898105992) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (283623336939, 195898105992) = (284883360055, 203911351541) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 5888 (0,0) = (284883360055, 203911351541) :=
  @joinHigh rowCost 1664 128 5760 (0,0) (283623336939, 195898105992) (284883360055, 203911351541) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (284883360055, 203911351541) = (286128366333, 212192967859) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6016 (0,0) = (286128366333, 212192967859) :=
  @joinHigh rowCost 1536 128 5888 (0,0) (284883360055, 203911351541) (286128366333, 212192967859) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (286128366333, 212192967859) = (287314879846, 220757944371) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6144 (0,0) = (287314879846, 220757944371) :=
  @joinHigh rowCost 1408 128 6016 (0,0) (286128366333, 212192967859) (287314879846, 220757944371) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (287314879846, 220757944371) = (288490168190, 229623032007) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6272 (0,0) = (288490168190, 229623032007) :=
  @joinHigh rowCost 1280 128 6144 (0,0) (287314879846, 220757944371) (288490168190, 229623032007) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (288490168190, 229623032007) = (289637434518, 238806245489) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6400 (0,0) = (289637434518, 238806245489) :=
  @joinHigh rowCost 1152 128 6272 (0,0) (288490168190, 229623032007) (289637434518, 238806245489) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (289637434518, 238806245489) = (290745497745, 248327522413) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 6528 (0,0) = (290745497745, 248327522413) :=
  @joinHigh rowCost 1024 128 6400 (0,0) (289637434518, 238806245489) (290745497745, 248327522413) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (290745497745, 248327522413) = (291842836561, 258208973980) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 6656 (0,0) = (291842836561, 258208973980) :=
  @joinHigh rowCost 896 128 6528 (0,0) (290745497745, 248327522413) (291842836561, 258208973980) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (291842836561, 258208973980) = (292899424787, 268474826320) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6784 (0,0) = (292899424787, 268474826320) :=
  @joinHigh rowCost 768 128 6656 (0,0) (291842836561, 258208973980) (292899424787, 268474826320) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (292899424787, 268474826320) = (293935288614, 279152227939) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6912 (0,0) = (293935288614, 279152227939) :=
  @joinHigh rowCost 640 128 6784 (0,0) (292899424787, 268474826320) (293935288614, 279152227939) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (293935288614, 279152227939) = (294955981061, 290271272206) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7040 (0,0) = (294955981061, 290271272206) :=
  @joinHigh rowCost 512 128 6912 (0,0) (293935288614, 279152227939) (294955981061, 290271272206) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (294955981061, 290271272206) = (296137513887, 301869872756) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7168 (0,0) = (296137513887, 301869872756) :=
  @joinHigh rowCost 384 128 7040 (0,0) (294955981061, 290271272206) (296137513887, 301869872756) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (296137513887, 301869872756) = (297528288546, 313995759488) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7296 (0,0) = (297528288546, 313995759488) :=
  @joinHigh rowCost 256 128 7168 (0,0) (296137513887, 301869872756) (297528288546, 313995759488) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (297528288546, 313995759488) = (299111277647, 326702282695) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7424 (0,0) = (299111277647, 326702282695) :=
  @joinHigh rowCost 128 128 7296 (0,0) (297528288546, 313995759488) (299111277647, 326702282695) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (299111277647, 326702282695) = (300871468011, 340049211047) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 7552 (0,0) = (300871468011, 340049211047) :=
  @joinHigh rowCost 0 128 7424 (0,0) (299111277647, 326702282695) (300871468011, 340049211047) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592464779068 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 572814129273 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 132484207 := by decide +kernel

theorem net_word : ((592464779068*(Y row-256)/Y row:ℕ):ℤ) - 572814129273 -
    squareWords row.lo row.hi row.bits Grid.Q = 4889405611 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 276) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^81-1 ≤ n) (upper : n ≤ 2^82-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=81) (upper:=82)
    (by omega : 2^81 ≤ n+1) (by omega : n+1 ≤ 2^82)
  have fit : packetCount (profile4096.row index) ≤ 276 := by decide
  exact @row_from_prefix theta root index 276 checked fit positive n score

end R27

end OppermannP2.HalfGreaves.CachedProfile.Family9600
