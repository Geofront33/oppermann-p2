import FiveSharedRows146To441StageData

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

private theorem word0 :
    momentWordAt 7409 512 bandCeiling 0=receiptWord words 0 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 0, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 0
private theorem word1 :
    momentWordAt 7409 512 bandCeiling 1=receiptWord words 1 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 1, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 1
private theorem word2 :
    momentWordAt 7409 512 bandCeiling 2=receiptWord words 2 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 2, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 2
private theorem word3 :
    momentWordAt 7409 512 bandCeiling 3=receiptWord words 3 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 3, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 3
private theorem word4 :
    momentWordAt 7409 512 bandCeiling 4=receiptWord words 4 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 4, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 4
private theorem word5 :
    momentWordAt 7409 512 bandCeiling 5=receiptWord words 5 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 5, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 5
private theorem word6 :
    momentWordAt 7409 512 bandCeiling 6=receiptWord words 6 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 6, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 6
private theorem word7 :
    momentWordAt 7409 512 bandCeiling 7=receiptWord words 7 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 7, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 7
private theorem word8 :
    momentWordAt 7409 512 bandCeiling 8=receiptWord words 8 :=
  fiveMomentPart% 512, momentTermAt 7409 bandCeiling 8, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 8

private theorem tickCheck : checkTicks 7410 9102 21105990=true :=
  fiveReceiptTrue%

private theorem moments (r : ℕ) (live : r < 9) : receiptWord words r=momentWordAt 7409 512 bandCeiling r := by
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

private theorem fall : receiptPart 0 512
    (fun j => (bandCeiling j-bandCeiling (j+1))*21105990)=receiptWord words 9 :=
  fiveMomentPart% 512, (fun j => (bandCeiling j-bandCeiling (j+1))*21105990), "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 9

private theorem rise : receiptPart 0 512 (variationTerm bandCeiling false)=receiptWord words 10 :=
  fiveMomentPart% 512, variationTerm bandCeiling false, "generated-inputs/oppermann-five-narrow146-to441/FiveSharedRows146To441-receipts/middle-chunks.txt", 10

theorem costMiddle {h d : ℕ} (positive : 0 < h) (chosen : d≤1180) :
    (∑ j∈range 512, (centeredFee (7409+j+d) (up (bandCeiling j) h)
      (up (bandCeiling (j+1)) h):ℝ)) ≤ middleBudget words 512 h d :=
  middle_cost_uniform (by decide) positive chosen (by decide) tickCheck moments fall rise

end FiveSharedRows146To441

/- Middle receipt SHA-256 dc90ded9863db60db2e881912a74e54b96c8fbcdd1d96913102b7113a485abea -/
