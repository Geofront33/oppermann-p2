import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low0 : lowWordFromBank (tape 0)=230516230943 :=
  headCostCheck% 230516230943

private theorem middle0Block0 : costWindow (middleCharge (tape 0)) 0 96=36138832981 :=
  headCostCheck% 36138832981

private theorem middle0 : costWindow (middleCharge (tape 0)) 0 96=36138832981 :=
  middle0Block0

private theorem high0Block0 : costWindow (centeredCharge (tape 0)) 0 256=19575491660 :=
  headCostCheck% 19575491660

private theorem high0Block1 : costWindow (centeredCharge (tape 0)) 256 256=16838374190 :=
  headCostCheck% 16838374190

private theorem high0Block2 : costWindow (centeredCharge (tape 0)) 512 256=14635570255 :=
  headCostCheck% 14635570255

private theorem high0Block3 : costWindow (centeredCharge (tape 0)) 768 256=12836762517 :=
  headCostCheck% 12836762517

private theorem high0Block4 : costWindow (centeredCharge (tape 0)) 1024 256=11349346360 :=
  headCostCheck% 11349346360

private theorem high0Block5 : costWindow (centeredCharge (tape 0)) 1280 256=10105713718 :=
  headCostCheck% 10105713718

private theorem high0Block6 : costWindow (centeredCharge (tape 0)) 1536 256=9055822607 :=
  headCostCheck% 9055822607

private theorem high0Block7 : costWindow (centeredCharge (tape 0)) 1792 256=8162090312 :=
  headCostCheck% 8162090312

private theorem high0Block8 : costWindow (centeredCharge (tape 0)) 2048 256=7395932888 :=
  headCostCheck% 7395932888

private theorem high0Block9 : costWindow (centeredCharge (tape 0)) 2304 256=6735363126 :=
  headCostCheck% 6735363126

private theorem high0Block10 : costWindow (centeredCharge (tape 0)) 2560 256=6163296264 :=
  headCostCheck% 6163296264

private theorem high0Block11 : costWindow (centeredCharge (tape 0)) 2816 256=5666174643 :=
  headCostCheck% 5666174643

private theorem high0Block12 : costWindow (centeredCharge (tape 0)) 3072 256=5234509240 :=
  headCostCheck% 5234509240

private theorem high0Block13 : costWindow (centeredCharge (tape 0)) 3328 256=4860477397 :=
  headCostCheck% 4860477397

private theorem high0Block14 : costWindow (centeredCharge (tape 0)) 3584 256=4533681219 :=
  headCostCheck% 4533681219

private theorem high0Block15 : costWindow (centeredCharge (tape 0)) 3840 256=4248335018 :=
  headCostCheck% 4248335018

private theorem high0Block16 : costWindow (centeredCharge (tape 0)) 4096 256=3999229590 :=
  headCostCheck% 3999229590

private theorem high0Block17 : costWindow (centeredCharge (tape 0)) 4352 256=3781881140 :=
  headCostCheck% 3781881140

private theorem high0Block18 : costWindow (centeredCharge (tape 0)) 4608 256=3606807077 :=
  headCostCheck% 3606807077

private theorem high0Block19 : costWindow (centeredCharge (tape 0)) 4864 128=1757793260 :=
  headCostCheck% 1757793260

private theorem high0 : costWindow (centeredCharge (tape 0)) 0 4992=160542652481 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high0Block0 high0Block1) (joinCost rfl high0Block2 (joinCost rfl high0Block3 high0Block4))) (joinCost rfl (joinCost rfl high0Block5 high0Block6) (joinCost rfl high0Block7 (joinCost rfl high0Block8 high0Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high0Block10 high0Block11) (joinCost rfl high0Block12 (joinCost rfl high0Block13 high0Block14))) (joinCost rfl (joinCost rfl high0Block15 high0Block16) (joinCost rfl high0Block17 (joinCost rfl high0Block18 high0Block19)))))

theorem cost0 : headPrefix (tape 0)=427197716405 :=
  headPrefix_of_replay low0 middle0 high0

#print axioms cost0


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
