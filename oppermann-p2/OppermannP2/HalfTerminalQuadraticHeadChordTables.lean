import OppermannP2.HalfTerminalQuadraticHeadCostReplay
import OppermannP2.HalfTerminalQuadraticSharedMomentVerified
import OppermannP2.HalfTerminalFiveReceiptArithmetic

/-! Integer receipts for the three endpoint tapes and the two chord corrections. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail.HeadChordData

open Lean Elab Term
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

private def dataPath : TermElabM System.FilePath := do
  let some sourceDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing head chord source directory"
  return sourceDir / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/head-chords"

elab "headChordTable%" : term => do
  let bytes ← IO.FS.readBinFile ((← dataPath) / "head-chords.bin")
  unless bytes.size=8*32965 do throwError "incorrect head chord tape length"
  return treeExpr (bytes ++ ByteArray.mk (Array.replicate 40 0)) 0 3297

private def packedTapes : WordTree := headChordTable%

def tape (t k : ℕ) : ℕ :=
  let position := 6593*t+(k-1600)
  (packedTapes.lookup (position/10) >>> (64*(position%10))) % 2^64

elab "headCostCheck%" amount:num : term <= expected => do
  let start ← IO.monoNanosNow
  let proof ← checkReceiptEquality expected (mkNatLit amount.getNat)
  let stop ← IO.monoNanosNow
  logInfo m!"Head cost block {(stop-start)/1000} microseconds"
  return proof

private theorem low0 : lowWordFromBank (tape 0)=229860112384 :=
  headCostCheck% 229860112384

private theorem middle0Block0 : costWindow (middleCharge (tape 0)) 0 96=35954405433 :=
  headCostCheck% 35954405433

private theorem middle0 : costWindow (middleCharge (tape 0)) 0 96=35954405433 :=
  middle0Block0

private theorem high0Block0 : costWindow (centeredCharge (tape 0)) 0 256=19457797297 :=
  headCostCheck% 19457797297

private theorem high0Block1 : costWindow (centeredCharge (tape 0)) 256 256=16729650670 :=
  headCostCheck% 16729650670

private theorem high0Block2 : costWindow (centeredCharge (tape 0)) 512 256=14534991397 :=
  headCostCheck% 14534991397

private theorem high0Block3 : costWindow (centeredCharge (tape 0)) 768 256=12743545082 :=
  headCostCheck% 12743545082

private theorem high0Block4 : costWindow (centeredCharge (tape 0)) 1024 256=11262834393 :=
  headCostCheck% 11262834393

private theorem high0Block5 : costWindow (centeredCharge (tape 0)) 1280 256=10025407328 :=
  headCostCheck% 10025407328

private theorem high0Block6 : costWindow (centeredCharge (tape 0)) 1536 256=8981400738 :=
  headCostCheck% 8981400738

private theorem high0Block7 : costWindow (centeredCharge (tape 0)) 1792 256=8093433758 :=
  headCostCheck% 8093433758

private theorem high0Block8 : costWindow (centeredCharge (tape 0)) 2048 256=7333137544 :=
  headCostCheck% 7333137544

private theorem high0Block9 : costWindow (centeredCharge (tape 0)) 2304 256=6678724832 :=
  headCostCheck% 6678724832

private theorem high0Block10 : costWindow (centeredCharge (tape 0)) 2560 256=6113211397 :=
  headCostCheck% 6113211397

private theorem high0Block11 : costWindow (centeredCharge (tape 0)) 2816 256=5622999094 :=
  headCostCheck% 5622999094

private theorem high0Block12 : costWindow (centeredCharge (tape 0)) 3072 256=5197292301 :=
  headCostCheck% 5197292301

private theorem high0Block13 : costWindow (centeredCharge (tape 0)) 3328 256=4826709571 :=
  headCostCheck% 4826709571

private theorem high0Block14 : costWindow (centeredCharge (tape 0)) 3584 256=4503531864 :=
  headCostCheck% 4503531864

private theorem high0Block15 : costWindow (centeredCharge (tape 0)) 3840 256=4221842244 :=
  headCostCheck% 4221842244

private theorem high0Block16 : costWindow (centeredCharge (tape 0)) 4096 256=3976452771 :=
  headCostCheck% 3976452771

private theorem high0Block17 : costWindow (centeredCharge (tape 0)) 4352 256=3762855484 :=
  headCostCheck% 3762855484

private theorem high0Block18 : costWindow (centeredCharge (tape 0)) 4608 256=3580392189 :=
  headCostCheck% 3580392189

private theorem high0Block19 : costWindow (centeredCharge (tape 0)) 4864 128=1740853071 :=
  headCostCheck% 1740853071

private theorem high0 : costWindow (centeredCharge (tape 0)) 0 4992=159387063025 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high0Block0 high0Block1) (joinCost rfl high0Block2 (joinCost rfl high0Block3 high0Block4))) (joinCost rfl (joinCost rfl high0Block5 high0Block6) (joinCost rfl high0Block7 (joinCost rfl high0Block8 high0Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high0Block10 high0Block11) (joinCost rfl high0Block12 (joinCost rfl high0Block13 high0Block14))) (joinCost rfl (joinCost rfl high0Block15 high0Block16) (joinCost rfl high0Block17 (joinCost rfl high0Block18 high0Block19)))))

theorem cost0 : headPrefix (tape 0)=425201580842 :=
  headPrefix_of_replay low0 middle0 high0

#print axioms cost0

private theorem low1 : lowWordFromBank (tape 1)=230390663837 :=
  headCostCheck% 230390663837

private theorem middle1Block0 : costWindow (middleCharge (tape 1)) 0 96=36054467303 :=
  headCostCheck% 36054467303

private theorem middle1 : costWindow (middleCharge (tape 1)) 0 96=36054467303 :=
  middle1Block0

private theorem high1Block0 : costWindow (centeredCharge (tape 1)) 0 256=19514597938 :=
  headCostCheck% 19514597938

private theorem high1Block1 : costWindow (centeredCharge (tape 1)) 256 256=16780107902 :=
  headCostCheck% 16780107902

private theorem high1Block2 : costWindow (centeredCharge (tape 1)) 512 256=14580131260 :=
  headCostCheck% 14580131260

private theorem high1Block3 : costWindow (centeredCharge (tape 1)) 768 256=12784146989 :=
  headCostCheck% 12784146989

private theorem high1Block4 : costWindow (centeredCharge (tape 1)) 1024 256=11299456763 :=
  headCostCheck% 11299456763

private theorem high1Block5 : costWindow (centeredCharge (tape 1)) 1280 256=10058390465 :=
  headCostCheck% 10058390465

private theorem high1Block6 : costWindow (centeredCharge (tape 1)) 1536 256=9010862439 :=
  headCostCheck% 9010862439

private theorem high1Block7 : costWindow (centeredCharge (tape 1)) 1792 256=8119256954 :=
  headCostCheck% 8119256954

private theorem high1Block8 : costWindow (centeredCharge (tape 1)) 2048 256=7354965035 :=
  headCostCheck% 7354965035

private theorem high1Block9 : costWindow (centeredCharge (tape 1)) 2304 256=6695982501 :=
  headCostCheck% 6695982501

private theorem high1Block10 : costWindow (centeredCharge (tape 1)) 2560 256=6125202125 :=
  headCostCheck% 6125202125

private theorem high1Block11 : costWindow (centeredCharge (tape 1)) 2816 256=5629096554 :=
  headCostCheck% 5629096554

private theorem high1Block12 : costWindow (centeredCharge (tape 1)) 3072 256=5196974966 :=
  headCostCheck% 5196974966

private theorem high1Block13 : costWindow (centeredCharge (tape 1)) 3328 256=4819509198 :=
  headCostCheck% 4819509198

private theorem high1Block14 : costWindow (centeredCharge (tape 1)) 3584 256=4489011005 :=
  headCostCheck% 4489011005

private theorem high1Block15 : costWindow (centeredCharge (tape 1)) 3840 256=4199606669 :=
  headCostCheck% 4199606669

private theorem high1Block16 : costWindow (centeredCharge (tape 1)) 4096 256=3946126778 :=
  headCostCheck% 3946126778

private theorem high1Block17 : costWindow (centeredCharge (tape 1)) 4352 256=3724228422 :=
  headCostCheck% 3724228422

private theorem high1Block18 : costWindow (centeredCharge (tape 1)) 4608 256=3530113640 :=
  headCostCheck% 3530113640

private theorem high1Block19 : costWindow (centeredCharge (tape 1)) 4864 128=1699945248 :=
  headCostCheck% 1699945248

private theorem high1 : costWindow (centeredCharge (tape 1)) 0 4992=159557712851 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high1Block0 high1Block1) (joinCost rfl high1Block2 (joinCost rfl high1Block3 high1Block4))) (joinCost rfl (joinCost rfl high1Block5 high1Block6) (joinCost rfl high1Block7 (joinCost rfl high1Block8 high1Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high1Block10 high1Block11) (joinCost rfl high1Block12 (joinCost rfl high1Block13 high1Block14))) (joinCost rfl (joinCost rfl high1Block15 high1Block16) (joinCost rfl high1Block17 (joinCost rfl high1Block18 high1Block19)))))

theorem cost1 : headPrefix (tape 1)=426002843991 :=
  headPrefix_of_replay low1 middle1 high1

#print axioms cost1

private theorem low2 : lowWordFromBank (tape 2)=230702365880 :=
  headCostCheck% 230702365880

private theorem middle2Block0 : costWindow (middleCharge (tape 2)) 0 96=36113254278 :=
  headCostCheck% 36113254278

private theorem middle2 : costWindow (middleCharge (tape 2)) 0 96=36113254278 :=
  middle2Block0

private theorem high2Block0 : costWindow (centeredCharge (tape 2)) 0 256=19547968896 :=
  headCostCheck% 19547968896

private theorem high2Block1 : costWindow (centeredCharge (tape 2)) 256 256=16809753360 :=
  headCostCheck% 16809753360

private theorem high2Block2 : costWindow (centeredCharge (tape 2)) 512 256=14606657647 :=
  headCostCheck% 14606657647

private theorem high2Block3 : costWindow (centeredCharge (tape 2)) 768 256=12808022107 :=
  headCostCheck% 12808022107

private theorem high2Block4 : costWindow (centeredCharge (tape 2)) 1024 256=11321029729 :=
  headCostCheck% 11321029729

private theorem high2Block5 : costWindow (centeredCharge (tape 2)) 1280 256=10077896662 :=
  headCostCheck% 10077896662

private theorem high2Block6 : costWindow (centeredCharge (tape 2)) 1536 256=9028422737 :=
  headCostCheck% 9028422737

private theorem high2Block7 : costWindow (centeredCharge (tape 2)) 1792 256=8134873587 :=
  headCostCheck% 8134873587

private theorem high2Block8 : costWindow (centeredCharge (tape 2)) 2048 256=7368513950 :=
  headCostCheck% 7368513950

private theorem high2Block9 : costWindow (centeredCharge (tape 2)) 2304 256=6707219910 :=
  headCostCheck% 6707219910

private theorem high2Block10 : costWindow (centeredCharge (tape 2)) 2560 256=6133775367 :=
  headCostCheck% 6133775367

private theorem high2Block11 : costWindow (centeredCharge (tape 2)) 2816 256=5634632339 :=
  headCostCheck% 5634632339

private theorem high2Block12 : costWindow (centeredCharge (tape 2)) 3072 256=5199159484 :=
  headCostCheck% 5199159484

private theorem high2Block13 : costWindow (centeredCharge (tape 2)) 3328 256=4818065923 :=
  headCostCheck% 4818065923

private theorem high2Block14 : costWindow (centeredCharge (tape 2)) 3584 256=4483687308 :=
  headCostCheck% 4483687308

private theorem high2Block15 : costWindow (centeredCharge (tape 2)) 3840 256=4190178562 :=
  headCostCheck% 4190178562

private theorem high2Block16 : costWindow (centeredCharge (tape 2)) 4096 256=3932383844 :=
  headCostCheck% 3932383844

private theorem high2Block17 : costWindow (centeredCharge (tape 2)) 4352 256=3705968512 :=
  headCostCheck% 3705968512

private theorem high2Block18 : costWindow (centeredCharge (tape 2)) 4608 256=3507268017 :=
  headCostCheck% 3507268017

private theorem high2Block19 : costWindow (centeredCharge (tape 2)) 4864 128=1686847478 :=
  headCostCheck% 1686847478

private theorem high2 : costWindow (centeredCharge (tape 2)) 0 4992=159702325419 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high2Block0 high2Block1) (joinCost rfl high2Block2 (joinCost rfl high2Block3 high2Block4))) (joinCost rfl (joinCost rfl high2Block5 high2Block6) (joinCost rfl high2Block7 (joinCost rfl high2Block8 high2Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high2Block10 high2Block11) (joinCost rfl high2Block12 (joinCost rfl high2Block13 high2Block14))) (joinCost rfl (joinCost rfl high2Block15 high2Block16) (joinCost rfl high2Block17 (joinCost rfl high2Block18 high2Block19)))))

theorem cost2 : headPrefix (tape 2)=426517945577 :=
  headPrefix_of_replay low2 middle2 high2

#print axioms cost2

private theorem low3 : lowWordFromBank (tape 3)=4597571 :=
  headCostCheck% 4597571

private theorem middle3Block0 : costWindow (middleCharge (tape 3)) 0 96=868211 :=
  headCostCheck% 868211

private theorem middle3 : costWindow (middleCharge (tape 3)) 0 96=868211 :=
  middle3Block0

private theorem high3Block0 : costWindow (centeredCharge (tape 3)) 0 256=492422 :=
  headCostCheck% 492422

private theorem high3Block1 : costWindow (centeredCharge (tape 3)) 256 256=437023 :=
  headCostCheck% 437023

private theorem high3Block2 : costWindow (centeredCharge (tape 3)) 512 256=389304 :=
  headCostCheck% 389304

private theorem high3Block3 : costWindow (centeredCharge (tape 3)) 768 256=345166 :=
  headCostCheck% 345166

private theorem high3Block4 : costWindow (centeredCharge (tape 3)) 1024 256=299346 :=
  headCostCheck% 299346

private theorem high3Block5 : costWindow (centeredCharge (tape 3)) 1280 256=245830 :=
  headCostCheck% 245830

private theorem high3Block6 : costWindow (centeredCharge (tape 3)) 1536 256=178072 :=
  headCostCheck% 178072

private theorem high3Block7 : costWindow (centeredCharge (tape 3)) 1792 256=88663 :=
  headCostCheck% 88663

private theorem high3Block8 : costWindow (centeredCharge (tape 3)) 2048 256=5951 :=
  headCostCheck% 5951

private theorem high3Block9 : costWindow (centeredCharge (tape 3)) 2304 256=0 :=
  headCostCheck% 0

private theorem high3Block10 : costWindow (centeredCharge (tape 3)) 2560 256=0 :=
  headCostCheck% 0

private theorem high3Block11 : costWindow (centeredCharge (tape 3)) 2816 256=0 :=
  headCostCheck% 0

private theorem high3Block12 : costWindow (centeredCharge (tape 3)) 3072 256=0 :=
  headCostCheck% 0

private theorem high3Block13 : costWindow (centeredCharge (tape 3)) 3328 256=0 :=
  headCostCheck% 0

private theorem high3Block14 : costWindow (centeredCharge (tape 3)) 3584 256=0 :=
  headCostCheck% 0

private theorem high3Block15 : costWindow (centeredCharge (tape 3)) 3840 256=0 :=
  headCostCheck% 0

private theorem high3Block16 : costWindow (centeredCharge (tape 3)) 4096 256=0 :=
  headCostCheck% 0

private theorem high3Block17 : costWindow (centeredCharge (tape 3)) 4352 256=0 :=
  headCostCheck% 0

private theorem high3Block18 : costWindow (centeredCharge (tape 3)) 4608 256=3135 :=
  headCostCheck% 3135

private theorem high3Block19 : costWindow (centeredCharge (tape 3)) 4864 128=22013 :=
  headCostCheck% 22013

private theorem high3 : costWindow (centeredCharge (tape 3)) 0 4992=2506925 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high3Block0 high3Block1) (joinCost rfl high3Block2 (joinCost rfl high3Block3 high3Block4))) (joinCost rfl (joinCost rfl high3Block5 high3Block6) (joinCost rfl high3Block7 (joinCost rfl high3Block8 high3Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high3Block10 high3Block11) (joinCost rfl high3Block12 (joinCost rfl high3Block13 high3Block14))) (joinCost rfl (joinCost rfl high3Block15 high3Block16) (joinCost rfl high3Block17 (joinCost rfl high3Block18 high3Block19)))))

theorem cost3 : headPrefix (tape 3)=7972707 :=
  headPrefix_of_replay low3 middle3 high3

#print axioms cost3

private theorem low4 : lowWordFromBank (tape 4)=1632117 :=
  headCostCheck% 1632117

private theorem middle4Block0 : costWindow (middleCharge (tape 4)) 0 96=308172 :=
  headCostCheck% 308172

private theorem middle4 : costWindow (middleCharge (tape 4)) 0 96=308172 :=
  middle4Block0

private theorem high4Block0 : costWindow (centeredCharge (tape 4)) 0 256=175031 :=
  headCostCheck% 175031

private theorem high4Block1 : costWindow (centeredCharge (tape 4)) 256 256=155451 :=
  headCostCheck% 155451

private theorem high4Block2 : costWindow (centeredCharge (tape 4)) 512 256=138794 :=
  headCostCheck% 138794

private theorem high4Block3 : costWindow (centeredCharge (tape 4)) 768 256=123863 :=
  headCostCheck% 123863

private theorem high4Block4 : costWindow (centeredCharge (tape 4)) 1024 256=109170 :=
  headCostCheck% 109170

private theorem high4Block5 : costWindow (centeredCharge (tape 4)) 1280 256=92876 :=
  headCostCheck% 92876

private theorem high4Block6 : costWindow (centeredCharge (tape 4)) 1536 256=73018 :=
  headCostCheck% 73018

private theorem high4Block7 : costWindow (centeredCharge (tape 4)) 1792 256=47365 :=
  headCostCheck% 47365

private theorem high4Block8 : costWindow (centeredCharge (tape 4)) 2048 256=14205 :=
  headCostCheck% 14205

private theorem high4Block9 : costWindow (centeredCharge (tape 4)) 2304 256=0 :=
  headCostCheck% 0

private theorem high4Block10 : costWindow (centeredCharge (tape 4)) 2560 256=0 :=
  headCostCheck% 0

private theorem high4Block11 : costWindow (centeredCharge (tape 4)) 2816 256=0 :=
  headCostCheck% 0

private theorem high4Block12 : costWindow (centeredCharge (tape 4)) 3072 256=0 :=
  headCostCheck% 0

private theorem high4Block13 : costWindow (centeredCharge (tape 4)) 3328 256=0 :=
  headCostCheck% 0

private theorem high4Block14 : costWindow (centeredCharge (tape 4)) 3584 256=0 :=
  headCostCheck% 0

private theorem high4Block15 : costWindow (centeredCharge (tape 4)) 3840 256=0 :=
  headCostCheck% 0

private theorem high4Block16 : costWindow (centeredCharge (tape 4)) 4096 256=0 :=
  headCostCheck% 0

private theorem high4Block17 : costWindow (centeredCharge (tape 4)) 4352 256=0 :=
  headCostCheck% 0

private theorem high4Block18 : costWindow (centeredCharge (tape 4)) 4608 256=0 :=
  headCostCheck% 0

private theorem high4Block19 : costWindow (centeredCharge (tape 4)) 4864 128=0 :=
  headCostCheck% 0

private theorem high4 : costWindow (centeredCharge (tape 4)) 0 4992=929773 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high4Block0 high4Block1) (joinCost rfl high4Block2 (joinCost rfl high4Block3 high4Block4))) (joinCost rfl (joinCost rfl high4Block5 high4Block6) (joinCost rfl high4Block7 (joinCost rfl high4Block8 high4Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high4Block10 high4Block11) (joinCost rfl high4Block12 (joinCost rfl high4Block13 high4Block14))) (joinCost rfl (joinCost rfl high4Block15 high4Block16) (joinCost rfl high4Block17 (joinCost rfl high4Block18 high4Block19)))))

theorem cost4 : headPrefix (tape 4)=2870062 :=
  headPrefix_of_replay low4 middle4 high4

#print axioms cost4

end OppermannP2.HalfTerminalQuadratic.CompressedTail.HeadChordData
