import FiveObservedChunk98
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSparseLimitAgreement


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveChunk98

private theorem accepted0 :
    LimitArchive.limits 0 = FiveObservedChunk98.limits 0 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 0) (actual := FiveObservedChunk98.limits 0) fiveReceiptTrue%

private theorem accepted1 :
    LimitArchive.limits 1 = FiveObservedChunk98.limits 1 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 1) (actual := FiveObservedChunk98.limits 1) fiveReceiptTrue%

private theorem accepted2 :
    LimitArchive.limits 2 = FiveObservedChunk98.limits 2 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 2) (actual := FiveObservedChunk98.limits 2) fiveReceiptTrue%

private theorem accepted3 :
    LimitArchive.limits 3 = FiveObservedChunk98.limits 3 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 3) (actual := FiveObservedChunk98.limits 3) fiveReceiptTrue%

private theorem accepted4 :
    LimitArchive.limits 4 = FiveObservedChunk98.limits 4 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 4) (actual := FiveObservedChunk98.limits 4) fiveReceiptTrue%

private theorem accepted5 :
    LimitArchive.limits 5 = FiveObservedChunk98.limits 5 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 5) (actual := FiveObservedChunk98.limits 5) fiveReceiptTrue%

private theorem accepted6 :
    LimitArchive.limits 6 = FiveObservedChunk98.limits 6 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 6) (actual := FiveObservedChunk98.limits 6) fiveReceiptTrue%

private theorem accepted7 :
    LimitArchive.limits 7 = FiveObservedChunk98.limits 7 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 7) (actual := FiveObservedChunk98.limits 7) fiveReceiptTrue%

private theorem accepted8 :
    LimitArchive.limits 8 = FiveObservedChunk98.limits 8 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 8) (actual := FiveObservedChunk98.limits 8) fiveReceiptTrue%

private theorem accepted9 :
    LimitArchive.limits 9 = FiveObservedChunk98.limits 9 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 9) (actual := FiveObservedChunk98.limits 9) fiveReceiptTrue%

private theorem accepted10 :
    LimitArchive.limits 10 = FiveObservedChunk98.limits 10 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 10) (actual := FiveObservedChunk98.limits 10) fiveReceiptTrue%

private theorem accepted11 :
    LimitArchive.limits 11 = FiveObservedChunk98.limits 11 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 11) (actual := FiveObservedChunk98.limits 11) fiveReceiptTrue%

private theorem accepted12 :
    LimitArchive.limits 12 = FiveObservedChunk98.limits 12 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 12) (actual := FiveObservedChunk98.limits 12) fiveReceiptTrue%

private theorem accepted13 :
    LimitArchive.limits 13 = FiveObservedChunk98.limits 13 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 13) (actual := FiveObservedChunk98.limits 13) fiveReceiptTrue%

private theorem accepted14 :
    LimitArchive.limits 14 = FiveObservedChunk98.limits 14 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 14) (actual := FiveObservedChunk98.limits 14) fiveReceiptTrue%

private theorem accepted15 :
    LimitArchive.limits 15 = FiveObservedChunk98.limits 15 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 15) (actual := FiveObservedChunk98.limits 15) fiveReceiptTrue%

private theorem accepted16 :
    LimitArchive.limits 16 = FiveObservedChunk98.limits 16 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 16) (actual := FiveObservedChunk98.limits 16) fiveReceiptTrue%

private theorem accepted17 :
    LimitArchive.limits 17 = FiveObservedChunk98.limits 17 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 17) (actual := FiveObservedChunk98.limits 17) fiveReceiptTrue%

private theorem accepted18 :
    LimitArchive.limits 18 = FiveObservedChunk98.limits 18 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 18) (actual := FiveObservedChunk98.limits 18) fiveReceiptTrue%

private theorem accepted19 :
    LimitArchive.limits 19 = FiveObservedChunk98.limits 19 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 19) (actual := FiveObservedChunk98.limits 19) fiveReceiptTrue%

private theorem accepted20 :
    LimitArchive.limits 20 = FiveObservedChunk98.limits 20 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 20) (actual := FiveObservedChunk98.limits 20) fiveReceiptTrue%

private theorem accepted21 :
    LimitArchive.limits 21 = FiveObservedChunk98.limits 21 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 21) (actual := FiveObservedChunk98.limits 21) fiveReceiptTrue%

private theorem accepted22 :
    LimitArchive.limits 22 = FiveObservedChunk98.limits 22 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 22) (actual := FiveObservedChunk98.limits 22) fiveReceiptTrue%

private theorem accepted23 :
    LimitArchive.limits 23 = FiveObservedChunk98.limits 23 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 23) (actual := FiveObservedChunk98.limits 23) fiveReceiptTrue%

private theorem accepted24 :
    LimitArchive.limits 24 = FiveObservedChunk98.limits 24 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 24) (actual := FiveObservedChunk98.limits 24) fiveReceiptTrue%

private theorem accepted25 :
    LimitArchive.limits 25 = FiveObservedChunk98.limits 25 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 25) (actual := FiveObservedChunk98.limits 25) fiveReceiptTrue%

private theorem accepted26 :
    LimitArchive.limits 26 = FiveObservedChunk98.limits 26 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 26) (actual := FiveObservedChunk98.limits 26) fiveReceiptTrue%

private theorem accepted27 :
    LimitArchive.limits 27 = FiveObservedChunk98.limits 27 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 27) (actual := FiveObservedChunk98.limits 27) fiveReceiptTrue%

private theorem accepted28 :
    LimitArchive.limits 28 = FiveObservedChunk98.limits 28 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 28) (actual := FiveObservedChunk98.limits 28) fiveReceiptTrue%

private theorem accepted29 :
    LimitArchive.limits 29 = FiveObservedChunk98.limits 29 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 29) (actual := FiveObservedChunk98.limits 29) fiveReceiptTrue%

private theorem accepted30 :
    LimitArchive.limits 30 = FiveObservedChunk98.limits 30 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 30) (actual := FiveObservedChunk98.limits 30) fiveReceiptTrue%

private theorem accepted31 :
    LimitArchive.limits 31 = FiveObservedChunk98.limits 31 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 31) (actual := FiveObservedChunk98.limits 31) fiveReceiptTrue%

private theorem accepted32 :
    LimitArchive.limits 32 = FiveObservedChunk98.limits 32 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 32) (actual := FiveObservedChunk98.limits 32) fiveReceiptTrue%

private theorem accepted33 :
    LimitArchive.limits 33 = FiveObservedChunk98.limits 33 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 33) (actual := FiveObservedChunk98.limits 33) fiveReceiptTrue%

private theorem accepted34 :
    LimitArchive.limits 34 = FiveObservedChunk98.limits 34 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 34) (actual := FiveObservedChunk98.limits 34) fiveReceiptTrue%

private theorem accepted35 :
    LimitArchive.limits 35 = FiveObservedChunk98.limits 35 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 35) (actual := FiveObservedChunk98.limits 35) fiveReceiptTrue%

private theorem accepted36 :
    LimitArchive.limits 36 = FiveObservedChunk98.limits 36 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 36) (actual := FiveObservedChunk98.limits 36) fiveReceiptTrue%

private theorem accepted37 :
    LimitArchive.limits 37 = FiveObservedChunk98.limits 37 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 37) (actual := FiveObservedChunk98.limits 37) fiveReceiptTrue%

private theorem accepted38 :
    LimitArchive.limits 38 = FiveObservedChunk98.limits 38 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 38) (actual := FiveObservedChunk98.limits 38) fiveReceiptTrue%

private theorem accepted39 :
    LimitArchive.limits 39 = FiveObservedChunk98.limits 39 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 39) (actual := FiveObservedChunk98.limits 39) fiveReceiptTrue%

private theorem accepted40 :
    LimitArchive.limits 40 = FiveObservedChunk98.limits 40 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 40) (actual := FiveObservedChunk98.limits 40) fiveReceiptTrue%

private theorem accepted41 :
    LimitArchive.limits 41 = FiveObservedChunk98.limits 41 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 41) (actual := FiveObservedChunk98.limits 41) fiveReceiptTrue%

private theorem accepted42 :
    LimitArchive.limits 42 = FiveObservedChunk98.limits 42 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 42) (actual := FiveObservedChunk98.limits 42) fiveReceiptTrue%

private theorem accepted43 :
    LimitArchive.limits 43 = FiveObservedChunk98.limits 43 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 43) (actual := FiveObservedChunk98.limits 43) fiveReceiptTrue%

private theorem accepted44 :
    LimitArchive.limits 44 = FiveObservedChunk98.limits 44 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 44) (actual := FiveObservedChunk98.limits 44) fiveReceiptTrue%

private theorem accepted45 :
    LimitArchive.limits 45 = FiveObservedChunk98.limits 45 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 45) (actual := FiveObservedChunk98.limits 45) fiveReceiptTrue%

private theorem accepted46 :
    LimitArchive.limits 46 = FiveObservedChunk98.limits 46 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 46) (actual := FiveObservedChunk98.limits 46) fiveReceiptTrue%

private theorem accepted47 :
    LimitArchive.limits 47 = FiveObservedChunk98.limits 47 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 47) (actual := FiveObservedChunk98.limits 47) fiveReceiptTrue%

private theorem accepted48 :
    LimitArchive.limits 48 = FiveObservedChunk98.limits 48 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 48) (actual := FiveObservedChunk98.limits 48) fiveReceiptTrue%

private theorem accepted49 :
    LimitArchive.limits 49 = FiveObservedChunk98.limits 49 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 49) (actual := FiveObservedChunk98.limits 49) fiveReceiptTrue%

private theorem accepted50 :
    LimitArchive.limits 50 = FiveObservedChunk98.limits 50 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 50) (actual := FiveObservedChunk98.limits 50) fiveReceiptTrue%

private theorem accepted51 :
    LimitArchive.limits 51 = FiveObservedChunk98.limits 51 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 51) (actual := FiveObservedChunk98.limits 51) fiveReceiptTrue%

private theorem accepted52 :
    LimitArchive.limits 52 = FiveObservedChunk98.limits 52 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 52) (actual := FiveObservedChunk98.limits 52) fiveReceiptTrue%

private theorem accepted53 :
    LimitArchive.limits 53 = FiveObservedChunk98.limits 53 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 53) (actual := FiveObservedChunk98.limits 53) fiveReceiptTrue%

private theorem accepted54 :
    LimitArchive.limits 54 = FiveObservedChunk98.limits 54 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 54) (actual := FiveObservedChunk98.limits 54) fiveReceiptTrue%

private theorem accepted55 :
    LimitArchive.limits 55 = FiveObservedChunk98.limits 55 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 55) (actual := FiveObservedChunk98.limits 55) fiveReceiptTrue%

private theorem accepted56 :
    LimitArchive.limits 56 = FiveObservedChunk98.limits 56 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 56) (actual := FiveObservedChunk98.limits 56) fiveReceiptTrue%

private theorem accepted57 :
    LimitArchive.limits 57 = FiveObservedChunk98.limits 57 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 57) (actual := FiveObservedChunk98.limits 57) fiveReceiptTrue%

private theorem accepted58 :
    LimitArchive.limits 58 = FiveObservedChunk98.limits 58 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 58) (actual := FiveObservedChunk98.limits 58) fiveReceiptTrue%

private theorem accepted59 :
    LimitArchive.limits 59 = FiveObservedChunk98.limits 59 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 59) (actual := FiveObservedChunk98.limits 59) fiveReceiptTrue%

private theorem accepted60 :
    LimitArchive.limits 60 = FiveObservedChunk98.limits 60 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 60) (actual := FiveObservedChunk98.limits 60) fiveReceiptTrue%

private theorem accepted61 :
    LimitArchive.limits 61 = FiveObservedChunk98.limits 61 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 61) (actual := FiveObservedChunk98.limits 61) fiveReceiptTrue%

private theorem accepted62 :
    LimitArchive.limits 62 = FiveObservedChunk98.limits 62 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 62) (actual := FiveObservedChunk98.limits 62) fiveReceiptTrue%

private theorem accepted63 :
    LimitArchive.limits 63 = FiveObservedChunk98.limits 63 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 63) (actual := FiveObservedChunk98.limits 63) fiveReceiptTrue%

private theorem accepted64 :
    LimitArchive.limits 64 = FiveObservedChunk98.limits 64 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 64) (actual := FiveObservedChunk98.limits 64) fiveReceiptTrue%

private theorem accepted65 :
    LimitArchive.limits 65 = FiveObservedChunk98.limits 65 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 65) (actual := FiveObservedChunk98.limits 65) fiveReceiptTrue%

private theorem accepted66 :
    LimitArchive.limits 66 = FiveObservedChunk98.limits 66 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 66) (actual := FiveObservedChunk98.limits 66) fiveReceiptTrue%

private theorem accepted67 :
    LimitArchive.limits 67 = FiveObservedChunk98.limits 67 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 67) (actual := FiveObservedChunk98.limits 67) fiveReceiptTrue%

private theorem accepted68 :
    LimitArchive.limits 68 = FiveObservedChunk98.limits 68 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 68) (actual := FiveObservedChunk98.limits 68) fiveReceiptTrue%

private theorem accepted69 :
    LimitArchive.limits 69 = FiveObservedChunk98.limits 69 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 69) (actual := FiveObservedChunk98.limits 69) fiveReceiptTrue%

private theorem accepted70 :
    LimitArchive.limits 70 = FiveObservedChunk98.limits 70 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 70) (actual := FiveObservedChunk98.limits 70) fiveReceiptTrue%

private theorem accepted71 :
    LimitArchive.limits 71 = FiveObservedChunk98.limits 71 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 71) (actual := FiveObservedChunk98.limits 71) fiveReceiptTrue%

private theorem accepted72 :
    LimitArchive.limits 72 = FiveObservedChunk98.limits 72 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 72) (actual := FiveObservedChunk98.limits 72) fiveReceiptTrue%

private theorem accepted73 :
    LimitArchive.limits 73 = FiveObservedChunk98.limits 73 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 73) (actual := FiveObservedChunk98.limits 73) fiveReceiptTrue%

private theorem accepted74 :
    LimitArchive.limits 74 = FiveObservedChunk98.limits 74 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 74) (actual := FiveObservedChunk98.limits 74) fiveReceiptTrue%

private theorem accepted75 :
    LimitArchive.limits 75 = FiveObservedChunk98.limits 75 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 75) (actual := FiveObservedChunk98.limits 75) fiveReceiptTrue%

private theorem accepted76 :
    LimitArchive.limits 76 = FiveObservedChunk98.limits 76 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 76) (actual := FiveObservedChunk98.limits 76) fiveReceiptTrue%

private theorem accepted77 :
    LimitArchive.limits 77 = FiveObservedChunk98.limits 77 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 77) (actual := FiveObservedChunk98.limits 77) fiveReceiptTrue%

private theorem accepted78 :
    LimitArchive.limits 78 = FiveObservedChunk98.limits 78 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 78) (actual := FiveObservedChunk98.limits 78) fiveReceiptTrue%

private theorem accepted79 :
    LimitArchive.limits 79 = FiveObservedChunk98.limits 79 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 79) (actual := FiveObservedChunk98.limits 79) fiveReceiptTrue%

private theorem accepted80 :
    LimitArchive.limits 80 = FiveObservedChunk98.limits 80 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 80) (actual := FiveObservedChunk98.limits 80) fiveReceiptTrue%

private theorem accepted81 :
    LimitArchive.limits 81 = FiveObservedChunk98.limits 81 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 81) (actual := FiveObservedChunk98.limits 81) fiveReceiptTrue%

private theorem accepted82 :
    LimitArchive.limits 82 = FiveObservedChunk98.limits 82 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 82) (actual := FiveObservedChunk98.limits 82) fiveReceiptTrue%

private theorem accepted83 :
    LimitArchive.limits 83 = FiveObservedChunk98.limits 83 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 83) (actual := FiveObservedChunk98.limits 83) fiveReceiptTrue%

private theorem accepted84 :
    LimitArchive.limits 84 = FiveObservedChunk98.limits 84 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 84) (actual := FiveObservedChunk98.limits 84) fiveReceiptTrue%

private theorem accepted85 :
    LimitArchive.limits 85 = FiveObservedChunk98.limits 85 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 85) (actual := FiveObservedChunk98.limits 85) fiveReceiptTrue%

private theorem accepted86 :
    LimitArchive.limits 86 = FiveObservedChunk98.limits 86 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 86) (actual := FiveObservedChunk98.limits 86) fiveReceiptTrue%

private theorem accepted87 :
    LimitArchive.limits 87 = FiveObservedChunk98.limits 87 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 87) (actual := FiveObservedChunk98.limits 87) fiveReceiptTrue%

private theorem accepted88 :
    LimitArchive.limits 88 = FiveObservedChunk98.limits 88 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 88) (actual := FiveObservedChunk98.limits 88) fiveReceiptTrue%

private theorem accepted89 :
    LimitArchive.limits 89 = FiveObservedChunk98.limits 89 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 89) (actual := FiveObservedChunk98.limits 89) fiveReceiptTrue%

private theorem accepted90 :
    LimitArchive.limits 90 = FiveObservedChunk98.limits 90 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 90) (actual := FiveObservedChunk98.limits 90) fiveReceiptTrue%

private theorem accepted91 :
    LimitArchive.limits 91 = FiveObservedChunk98.limits 91 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 91) (actual := FiveObservedChunk98.limits 91) fiveReceiptTrue%

private theorem accepted92 :
    LimitArchive.limits 92 = FiveObservedChunk98.limits 92 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 92) (actual := FiveObservedChunk98.limits 92) fiveReceiptTrue%

private theorem accepted93 :
    LimitArchive.limits 93 = FiveObservedChunk98.limits 93 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 93) (actual := FiveObservedChunk98.limits 93) fiveReceiptTrue%

private theorem accepted94 :
    LimitArchive.limits 94 = FiveObservedChunk98.limits 94 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 94) (actual := FiveObservedChunk98.limits 94) fiveReceiptTrue%

private theorem accepted95 :
    LimitArchive.limits 95 = FiveObservedChunk98.limits 95 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 95) (actual := FiveObservedChunk98.limits 95) fiveReceiptTrue%

private theorem accepted96 :
    LimitArchive.limits 96 = FiveObservedChunk98.limits 96 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 96) (actual := FiveObservedChunk98.limits 96) fiveReceiptTrue%

private theorem accepted97 :
    LimitArchive.limits 97 = FiveObservedChunk98.limits 97 :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 97) (actual := FiveObservedChunk98.limits 97) fiveReceiptTrue%

attribute [local irreducible] LimitArchive.limits FiveObservedChunk98.limits

private def Agrees (first past : ℕ) : Prop :=
  ∀ i, first ≤ i → i < past → LimitArchive.limits i = FiveObservedChunk98.limits i

private theorem agreementAt (first past : ℕ) (next : first+1=past)
    (equal : LimitArchive.limits first = FiveObservedChunk98.limits first) : Agrees first past := by
  intro i early late
  have same : i=first := by omega
  subst i
  exact equal

private theorem agreementAppend (first mid past : ℕ)
    (early : Agrees first mid) (late : Agrees mid past) : Agrees first past := by
  intro i left right
  by_cases before : i < mid
  · exact early i left before
  · exact late i (Nat.le_of_not_gt before) right

theorem agreement : Agrees 0 98 :=
  (agreementAppend 0 49 98 (agreementAppend 0 24 49 (agreementAppend 0 12 24 (agreementAppend 0 6 12 (agreementAppend 0 3 6 (agreementAppend 0 1 3 (agreementAt 0 1 rfl accepted0) (agreementAppend 1 2 3 (agreementAt 1 2 rfl accepted1) (agreementAt 2 3 rfl accepted2))) (agreementAppend 3 4 6 (agreementAt 3 4 rfl accepted3) (agreementAppend 4 5 6 (agreementAt 4 5 rfl accepted4) (agreementAt 5 6 rfl accepted5)))) (agreementAppend 6 9 12 (agreementAppend 6 7 9 (agreementAt 6 7 rfl accepted6) (agreementAppend 7 8 9 (agreementAt 7 8 rfl accepted7) (agreementAt 8 9 rfl accepted8))) (agreementAppend 9 10 12 (agreementAt 9 10 rfl accepted9) (agreementAppend 10 11 12 (agreementAt 10 11 rfl accepted10) (agreementAt 11 12 rfl accepted11))))) (agreementAppend 12 18 24 (agreementAppend 12 15 18 (agreementAppend 12 13 15 (agreementAt 12 13 rfl accepted12) (agreementAppend 13 14 15 (agreementAt 13 14 rfl accepted13) (agreementAt 14 15 rfl accepted14))) (agreementAppend 15 16 18 (agreementAt 15 16 rfl accepted15) (agreementAppend 16 17 18 (agreementAt 16 17 rfl accepted16) (agreementAt 17 18 rfl accepted17)))) (agreementAppend 18 21 24 (agreementAppend 18 19 21 (agreementAt 18 19 rfl accepted18) (agreementAppend 19 20 21 (agreementAt 19 20 rfl accepted19) (agreementAt 20 21 rfl accepted20))) (agreementAppend 21 22 24 (agreementAt 21 22 rfl accepted21) (agreementAppend 22 23 24 (agreementAt 22 23 rfl accepted22) (agreementAt 23 24 rfl accepted23)))))) (agreementAppend 24 36 49 (agreementAppend 24 30 36 (agreementAppend 24 27 30 (agreementAppend 24 25 27 (agreementAt 24 25 rfl accepted24) (agreementAppend 25 26 27 (agreementAt 25 26 rfl accepted25) (agreementAt 26 27 rfl accepted26))) (agreementAppend 27 28 30 (agreementAt 27 28 rfl accepted27) (agreementAppend 28 29 30 (agreementAt 28 29 rfl accepted28) (agreementAt 29 30 rfl accepted29)))) (agreementAppend 30 33 36 (agreementAppend 30 31 33 (agreementAt 30 31 rfl accepted30) (agreementAppend 31 32 33 (agreementAt 31 32 rfl accepted31) (agreementAt 32 33 rfl accepted32))) (agreementAppend 33 34 36 (agreementAt 33 34 rfl accepted33) (agreementAppend 34 35 36 (agreementAt 34 35 rfl accepted34) (agreementAt 35 36 rfl accepted35))))) (agreementAppend 36 42 49 (agreementAppend 36 39 42 (agreementAppend 36 37 39 (agreementAt 36 37 rfl accepted36) (agreementAppend 37 38 39 (agreementAt 37 38 rfl accepted37) (agreementAt 38 39 rfl accepted38))) (agreementAppend 39 40 42 (agreementAt 39 40 rfl accepted39) (agreementAppend 40 41 42 (agreementAt 40 41 rfl accepted40) (agreementAt 41 42 rfl accepted41)))) (agreementAppend 42 45 49 (agreementAppend 42 43 45 (agreementAt 42 43 rfl accepted42) (agreementAppend 43 44 45 (agreementAt 43 44 rfl accepted43) (agreementAt 44 45 rfl accepted44))) (agreementAppend 45 47 49 (agreementAppend 45 46 47 (agreementAt 45 46 rfl accepted45) (agreementAt 46 47 rfl accepted46)) (agreementAppend 47 48 49 (agreementAt 47 48 rfl accepted47) (agreementAt 48 49 rfl accepted48))))))) (agreementAppend 49 73 98 (agreementAppend 49 61 73 (agreementAppend 49 55 61 (agreementAppend 49 52 55 (agreementAppend 49 50 52 (agreementAt 49 50 rfl accepted49) (agreementAppend 50 51 52 (agreementAt 50 51 rfl accepted50) (agreementAt 51 52 rfl accepted51))) (agreementAppend 52 53 55 (agreementAt 52 53 rfl accepted52) (agreementAppend 53 54 55 (agreementAt 53 54 rfl accepted53) (agreementAt 54 55 rfl accepted54)))) (agreementAppend 55 58 61 (agreementAppend 55 56 58 (agreementAt 55 56 rfl accepted55) (agreementAppend 56 57 58 (agreementAt 56 57 rfl accepted56) (agreementAt 57 58 rfl accepted57))) (agreementAppend 58 59 61 (agreementAt 58 59 rfl accepted58) (agreementAppend 59 60 61 (agreementAt 59 60 rfl accepted59) (agreementAt 60 61 rfl accepted60))))) (agreementAppend 61 67 73 (agreementAppend 61 64 67 (agreementAppend 61 62 64 (agreementAt 61 62 rfl accepted61) (agreementAppend 62 63 64 (agreementAt 62 63 rfl accepted62) (agreementAt 63 64 rfl accepted63))) (agreementAppend 64 65 67 (agreementAt 64 65 rfl accepted64) (agreementAppend 65 66 67 (agreementAt 65 66 rfl accepted65) (agreementAt 66 67 rfl accepted66)))) (agreementAppend 67 70 73 (agreementAppend 67 68 70 (agreementAt 67 68 rfl accepted67) (agreementAppend 68 69 70 (agreementAt 68 69 rfl accepted68) (agreementAt 69 70 rfl accepted69))) (agreementAppend 70 71 73 (agreementAt 70 71 rfl accepted70) (agreementAppend 71 72 73 (agreementAt 71 72 rfl accepted71) (agreementAt 72 73 rfl accepted72)))))) (agreementAppend 73 85 98 (agreementAppend 73 79 85 (agreementAppend 73 76 79 (agreementAppend 73 74 76 (agreementAt 73 74 rfl accepted73) (agreementAppend 74 75 76 (agreementAt 74 75 rfl accepted74) (agreementAt 75 76 rfl accepted75))) (agreementAppend 76 77 79 (agreementAt 76 77 rfl accepted76) (agreementAppend 77 78 79 (agreementAt 77 78 rfl accepted77) (agreementAt 78 79 rfl accepted78)))) (agreementAppend 79 82 85 (agreementAppend 79 80 82 (agreementAt 79 80 rfl accepted79) (agreementAppend 80 81 82 (agreementAt 80 81 rfl accepted80) (agreementAt 81 82 rfl accepted81))) (agreementAppend 82 83 85 (agreementAt 82 83 rfl accepted82) (agreementAppend 83 84 85 (agreementAt 83 84 rfl accepted83) (agreementAt 84 85 rfl accepted84))))) (agreementAppend 85 91 98 (agreementAppend 85 88 91 (agreementAppend 85 86 88 (agreementAt 85 86 rfl accepted85) (agreementAppend 86 87 88 (agreementAt 86 87 rfl accepted86) (agreementAt 87 88 rfl accepted87))) (agreementAppend 88 89 91 (agreementAt 88 89 rfl accepted88) (agreementAppend 89 90 91 (agreementAt 89 90 rfl accepted89) (agreementAt 90 91 rfl accepted90)))) (agreementAppend 91 94 98 (agreementAppend 91 92 94 (agreementAt 91 92 rfl accepted91) (agreementAppend 92 93 94 (agreementAt 92 93 rfl accepted92) (agreementAt 93 94 rfl accepted93))) (agreementAppend 94 96 98 (agreementAppend 94 95 96 (agreementAt 94 95 rfl accepted94) (agreementAt 95 96 rfl accepted95)) (agreementAppend 96 97 98 (agreementAt 96 97 rfl accepted96) (agreementAt 97 98 rfl accepted97))))))))

theorem segment : ObservedSegment LimitArchive.limits 0 98 FivePackedReplay.Through8.initial FivePackedReplay.Through98.ending :=
  FiveObservedChunk98.segment.change_limits fun i early late => (agreement i early late).symm

end FiveArchiveChunk98
