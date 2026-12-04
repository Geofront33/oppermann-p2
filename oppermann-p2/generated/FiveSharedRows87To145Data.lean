import OppermannP2.HalfTerminalFiveSharedBatch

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

namespace FiveSharedRows87To145

private def stageWords : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-stages.bin" 1536
private def ceilingWords : FeeBlocks := fiveFeeBlocks% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-ceilings.bin" 1536
private def midStage (j : ℕ) : ℕ := stageWords.get j
private def midCeiling (j : ℕ) : ℕ := ceilingWords.get j
def bandCeiling (j : ℕ) : ℕ := if j < 1536 then midCeiling j else SharedTailWide.ceiling 0
def shifts : List ℕ := [0, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240, 256, 272, 288, 304, 320, 336, 352, 368, 384, 400, 416, 432, 448, 464, 480, 496, 512, 528, 544, 560, 576, 592, 608, 624, 640, 656, 672, 688, 704, 720, 736, 752, 768, 784, 800, 816, 832, 848, 864, 880, 896, 912, 928]
def words : List ℕ := fiveMomentWords% "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-moments.txt"


private theorem eligible : checkMiddle 27376 16 13938 1536 midStage=true := fiveReceiptTrue%

private theorem cached :
    sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths 16 13938
      midStage midCeiling 0 1536=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, 16, 13938, midStage, midCeiling, 1536

private theorem checked : sharedLimitCheck LimitArchive.bank 16 13938 midStage midCeiling 0 1536=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked 16 13938 midStage midCeiling 0 1536).symm.trans cached

def envelope : SharedMiddle LimitArchive.limits 27376 16 13938 (sharedStart 16) cap :=
  middleOfChecks midStage midCeiling (by decide) eligible checked

theorem middleRead (j : ℕ) (live : j < 1536) : envelope.ceiling (13938+j)=bandCeiling j := by
  simp only [envelope,middleOfChecks,bandCeiling,ite_eq_left live,Nat.add_sub_cancel_left]

theorem boundary : bandCeiling 1536=SharedTailWide.ceiling 0 := by
  simp only [bandCeiling,lt_irrefl,ite_false]

private theorem word0 :
    momentWordAt 7777 1536 bandCeiling 0=receiptWord words 0 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 0, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 0
private theorem word1 :
    momentWordAt 7777 1536 bandCeiling 1=receiptWord words 1 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 1, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 1
private theorem word2 :
    momentWordAt 7777 1536 bandCeiling 2=receiptWord words 2 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 2, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 2
private theorem word3 :
    momentWordAt 7777 1536 bandCeiling 3=receiptWord words 3 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 3, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 3
private theorem word4 :
    momentWordAt 7777 1536 bandCeiling 4=receiptWord words 4 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 4, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 4
private theorem word5 :
    momentWordAt 7777 1536 bandCeiling 5=receiptWord words 5 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 5, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 5
private theorem word6 :
    momentWordAt 7777 1536 bandCeiling 6=receiptWord words 6 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 6, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 6
private theorem word7 :
    momentWordAt 7777 1536 bandCeiling 7=receiptWord words 7 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 7, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 7
private theorem word8 :
    momentWordAt 7777 1536 bandCeiling 8=receiptWord words 8 :=
  fiveMomentPart% 1536, momentTermAt 7777 bandCeiling 8, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 8

private theorem moments (r : ℕ) (live : r < 9) : receiptWord words r=momentWordAt 7777 1536 bandCeiling r := by
  interval_cases r
  · exact word0.symm
  · exact word1.symm
  · exact word2.symm
  · exact word3.symm
  · exact word4.symm
  · exact word5.symm
  · exact word6.symm
  · exact word7.symm
  · exact word8.symm

private theorem fall : receiptPart 0 1536
    (fun j => (bandCeiling j-bandCeiling (j+1))*fallingTicks 7777 shifts j)=receiptWord words 9 :=
  fiveMomentPart% 1536, (fun j => (bandCeiling j-bandCeiling (j+1))*fallingTicks 7777 shifts j), "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 9

private theorem rise : receiptPart 0 1536 (variationTerm bandCeiling false)=receiptWord words 10 :=
  fiveMomentPart% 1536, variationTerm bandCeiling false, "generated-inputs/oppermann-five-wide87-to145/FiveSharedRows87To145-receipts/middle-chunks.txt", 10

theorem costMiddle {h d : ℕ} (positive : 0 < h) (chosen : d∈shifts) :
    (∑ j∈range 1536, (centeredFee (7777+j+d) (up (bandCeiling j) h)
      (up (bandCeiling (j+1)) h):ℝ)) ≤ middleBudget words 1536 h d :=
  middle_cost (by decide) positive chosen moments fall rise

end FiveSharedRows87To145

/- Middle receipt SHA-256 7625e9a8cbde28a27b915704ad6a57617d28de7ecb7ffe3bcc169b21f0e20dca -/
