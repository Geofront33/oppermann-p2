import OppermannP2.HalfTerminalFiveSharedBatch
import OppermannP2.HalfTerminalFiveSharedBatchUniformTicks
import OppermannP2.HalfTerminalFiveSharedHeadPool

open OppermannP2 OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee lowWord lowWordFromBank lowWord_eq_bank middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveSharedRows146To441

private def stageWords : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-stages.bin" 512
private def ceilingWords : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-ceilings.bin" 512
private def midStage (j : ℕ) : ℕ := stageWords.get j
private def midCeiling (j : ℕ) : ℕ := ceilingWords.get j
def bandCeiling (j : ℕ) : ℕ := if j < 512 then midCeiling j else SharedTailNarrow.ceiling 0
def shifts : List ℕ := [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228, 232, 236, 240, 244, 248, 252, 256, 260, 264, 268, 272, 276, 280, 284, 288, 292, 296, 300, 304, 308, 312, 316, 320, 324, 328, 332, 336, 340, 344, 348, 352, 356, 360, 364, 368, 372, 376, 380, 384, 388, 392, 396, 400, 404, 408, 412, 416, 420, 424, 428, 432, 436, 440, 444, 448, 452, 456, 460, 464, 468, 472, 476, 480, 484, 488, 492, 496, 500, 504, 508, 512, 516, 520, 524, 528, 532, 536, 540, 544, 548, 552, 556, 560, 564, 568, 572, 576, 580, 584, 588, 592, 596, 600, 604, 608, 612, 616, 620, 624, 628, 632, 636, 640, 644, 648, 652, 656, 660, 664, 668, 672, 676, 680, 684, 688, 692, 696, 700, 704, 708, 712, 716, 720, 724, 728, 732, 736, 740, 744, 748, 752, 756, 760, 764, 768, 772, 776, 780, 784, 788, 792, 796, 800, 804, 808, 812, 816, 820, 824, 828, 832, 836, 840, 844, 848, 852, 856, 860, 864, 868, 872, 876, 880, 884, 888, 892, 896, 900, 904, 908, 912, 916, 920, 924, 928, 932, 936, 940, 944, 948, 952, 956, 960, 964, 968, 972, 976, 980, 984, 988, 992, 996, 1000, 1004, 1008, 1012, 1016, 1020, 1024, 1028, 1032, 1036, 1040, 1044, 1048, 1052, 1056, 1060, 1064, 1068, 1072, 1076, 1080, 1084, 1088, 1092, 1096, 1100, 1104, 1108, 1112, 1116, 1120, 1124, 1128, 1132, 1136, 1140, 1144, 1148, 1152, 1156, 1160, 1164, 1168, 1172, 1176, 1180]
def words : List ℕ := fiveMomentWords% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-moments.txt"


private def poolStages : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/pool-stages.bin" 5385
private def poolPrices : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/pool-ceilings.bin" 5385

def poolMask : ℕ := 79584679591919643558290486938796418448625025709408135202354173321045380458208612399353545024117306677882186494910062763102217539765669246030477780842337481580923172203103402527551077069563883343344048398177141157477578127937863118798151695740413297805868059675768812646746015065893737343303312934784986658578783397402980154502683705114737692596120753994972345199171680042656065921619032378275262713061233943990007772730550978781997710800597719251537404327963568224260081789680457165228149160229205823468677965320433075585804748225672123556842917933374238425181357607963263255554289848066715186049689294946150340221672836128516306412351606978204463714440048081791565531276610946223281019236638249045871686484603488618543089677500416

private theorem poolChecked : checkRange (checkPoolAt LimitArchive.bank LimitArchive.lengths
    4 7241 poolStages.get poolPrices.get) 0 5385=true :=
  fiveHeadRange% (checkPoolAt LimitArchive.bank LimitArchive.lengths
    4 7241 poolStages.get poolPrices.get), 5385

noncomputable def headPool : HeadPool LimitArchive.bank 4 :=
  headPoolOfCheck LimitArchive.lengths_checked poolStages.get poolPrices.get poolChecked


private def commonTape : ℕ := fiveStages% "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/head-stage-prefix.bin", 0, 5745

def commonHead (k : ℕ) : ℕ := StageCap.digit commonTape (k-1664)

theorem commonHeadChecked : SharedReceipts.checkStages commonHead cap 1664 5745=true :=
  fiveReceiptTrue%


private theorem eligible : checkMiddle 28320 4 12626 512 midStage=true := fiveReceiptTrue%

private theorem cached :
    sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 4 12626
      midStage midCeiling 0 512=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 4, 12626, midStage, midCeiling, 512

private theorem checked : sharedLimitCheck LimitArchive.bank 4 12626 midStage midCeiling 0 512=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 4 12626 midStage midCeiling 0 512).symm.trans cached

def envelope : SharedMiddle LimitArchive.limits 28320 4 12626 (sharedStart 4) cap :=
  middleOfChecks midStage midCeiling (by decide) eligible checked

theorem middleRead (j : ℕ) (live : j < 512) : envelope.ceiling (12626+j)=bandCeiling j := by
  simp only [envelope,middleOfChecks,bandCeiling,ite_eq_left live,Nat.add_sub_cancel_left]

theorem boundary : bandCeiling 512=SharedTailNarrow.ceiling 0 := by
  simp only [bandCeiling,lt_irrefl,ite_false]


end FiveSharedRows146To441

/- Stage receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea -/
