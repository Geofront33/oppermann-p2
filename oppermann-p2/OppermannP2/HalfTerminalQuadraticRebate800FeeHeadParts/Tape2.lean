import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low2 : lowWordFromBank (tape 2)=230838537441 :=
  headCostCheck% 230838537441

private theorem middle2Block0 : costWindow (middleCharge (tape 2)) 0 96=36198308896 :=
  headCostCheck% 36198308896

private theorem middle2 : costWindow (middleCharge (tape 2)) 0 96=36198308896 :=
  middle2Block0

private theorem high2Block0 : costWindow (centeredCharge (tape 2)) 0 256=19609108612 :=
  headCostCheck% 19609108612

private theorem high2Block1 : costWindow (centeredCharge (tape 2)) 256 256=16868137135 :=
  headCostCheck% 16868137135

private theorem high2Block2 : costWindow (centeredCharge (tape 2)) 512 256=14662121027 :=
  headCostCheck% 14662121027

private theorem high2Block3 : costWindow (centeredCharge (tape 2)) 768 256=12860591311 :=
  headCostCheck% 12860591311

private theorem high2Block4 : costWindow (centeredCharge (tape 2)) 1024 256=11370813410 :=
  headCostCheck% 11370813410

private theorem high2Block5 : costWindow (centeredCharge (tape 2)) 1280 256=10125055034 :=
  headCostCheck% 10125055034

private theorem high2Block6 : costWindow (centeredCharge (tape 2)) 1536 256=9073150093 :=
  headCostCheck% 9073150093

private theorem high2Block7 : costWindow (centeredCharge (tape 2)) 1792 256=8177387993 :=
  headCostCheck% 8177387993

private theorem high2Block8 : costWindow (centeredCharge (tape 2)) 2048 256=7409051334 :=
  headCostCheck% 7409051334

private theorem high2Block9 : costWindow (centeredCharge (tape 2)) 2304 256=6746025014 :=
  headCostCheck% 6746025014

private theorem high2Block10 : costWindow (centeredCharge (tape 2)) 2560 256=6171108827 :=
  headCostCheck% 6171108827

private theorem high2Block11 : costWindow (centeredCharge (tape 2)) 2816 256=5670751530 :=
  headCostCheck% 5670751530

private theorem high2Block12 : costWindow (centeredCharge (tape 2)) 3072 256=5234566030 :=
  headCostCheck% 5234566030

private theorem high2Block13 : costWindow (centeredCharge (tape 2)) 3328 256=4853709290 :=
  headCostCheck% 4853709290

private theorem high2Block14 : costWindow (centeredCharge (tape 2)) 3584 256=4520132979 :=
  headCostCheck% 4520132979

private theorem high2Block15 : costWindow (centeredCharge (tape 2)) 3840 256=4227647606 :=
  headCostCheck% 4227647606

private theorem high2Block16 : costWindow (centeredCharge (tape 2)) 4096 256=3971065433 :=
  headCostCheck% 3971065433

private theorem high2Block17 : costWindow (centeredCharge (tape 2)) 4352 256=3746024481 :=
  headCostCheck% 3746024481

private theorem high2Block18 : costWindow (centeredCharge (tape 2)) 4608 256=3548740180 :=
  headCostCheck% 3548740180

private theorem high2Block19 : costWindow (centeredCharge (tape 2)) 4864 128=1709764531 :=
  headCostCheck% 1709764531

private theorem high2 : costWindow (centeredCharge (tape 2)) 0 4992=160554951850 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high2Block0 high2Block1) (joinCost rfl high2Block2 (joinCost rfl high2Block3 high2Block4))) (joinCost rfl (joinCost rfl high2Block5 high2Block6) (joinCost rfl high2Block7 (joinCost rfl high2Block8 high2Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high2Block10 high2Block11) (joinCost rfl high2Block12 (joinCost rfl high2Block13 high2Block14))) (joinCost rfl (joinCost rfl high2Block15 high2Block16) (joinCost rfl high2Block17 (joinCost rfl high2Block18 high2Block19)))))

theorem cost2 : headPrefix (tape 2)=427591798187 :=
  headPrefix_of_replay low2 middle2 high2

#print axioms cost2


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
