import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low9 : lowWordFromBank (tape 9)=231074996765 :=
  headCostCheck% 231074996765

private theorem middle9Block0 : costWindow (middleCharge (tape 9)) 0 96=36241943254 :=
  headCostCheck% 36241943254

private theorem middle9 : costWindow (middleCharge (tape 9)) 0 96=36241943254 :=
  middle9Block0

private theorem high9Block0 : costWindow (centeredCharge (tape 9)) 0 256=19633771699 :=
  headCostCheck% 19633771699

private theorem high9Block1 : costWindow (centeredCharge (tape 9)) 256 256=16889973216 :=
  headCostCheck% 16889973216

private theorem high9Block2 : costWindow (centeredCharge (tape 9)) 512 256=14681602392 :=
  headCostCheck% 14681602392

private theorem high9Block3 : costWindow (centeredCharge (tape 9)) 768 256=12878081504 :=
  headCostCheck% 12878081504

private theorem high9Block4 : costWindow (centeredCharge (tape 9)) 1024 256=11386585409 :=
  headCostCheck% 11386585409

private theorem high9Block5 : costWindow (centeredCharge (tape 9)) 1280 256=10139297205 :=
  headCostCheck% 10139297205

private theorem high9Block6 : costWindow (centeredCharge (tape 9)) 1536 256=9085966973 :=
  headCostCheck% 9085966973

private theorem high9Block7 : costWindow (centeredCharge (tape 9)) 1792 256=8188798592 :=
  headCostCheck% 8188798592

private theorem high9Block8 : costWindow (centeredCharge (tape 9)) 2048 256=7418984721 :=
  headCostCheck% 7418984721

private theorem high9Block9 : costWindow (centeredCharge (tape 9)) 2304 256=6754321976 :=
  headCostCheck% 6754321976

private theorem high9Block10 : costWindow (centeredCharge (tape 9)) 2560 256=6177521480 :=
  headCostCheck% 6177521480

private theorem high9Block11 : costWindow (centeredCharge (tape 9)) 2816 256=5674994873 :=
  headCostCheck% 5674994873

private theorem high9Block12 : costWindow (centeredCharge (tape 9)) 3072 256=5236400074 :=
  headCostCheck% 5236400074

private theorem high9Block13 : costWindow (centeredCharge (tape 9)) 3328 256=4852130587 :=
  headCostCheck% 4852130587

private theorem high9Block14 : costWindow (centeredCharge (tape 9)) 3584 256=4514345867 :=
  headCostCheck% 4514345867

private theorem high9Block15 : costWindow (centeredCharge (tape 9)) 3840 256=4217421298 :=
  headCostCheck% 4217421298

private theorem high9Block16 : costWindow (centeredCharge (tape 9)) 4096 256=3956174745 :=
  headCostCheck% 3956174745

private theorem high9Block17 : costWindow (centeredCharge (tape 9)) 4352 256=3726256056 :=
  headCostCheck% 3726256056

private theorem high9Block18 : costWindow (centeredCharge (tape 9)) 4608 256=3523986110 :=
  headCostCheck% 3523986110

private theorem high9Block19 : costWindow (centeredCharge (tape 9)) 4864 128=1693872026 :=
  headCostCheck% 1693872026

private theorem high9 : costWindow (centeredCharge (tape 9)) 0 4992=160630486803 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high9Block0 high9Block1) (joinCost rfl high9Block2 (joinCost rfl high9Block3 high9Block4))) (joinCost rfl (joinCost rfl high9Block5 high9Block6) (joinCost rfl high9Block7 (joinCost rfl high9Block8 high9Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high9Block10 high9Block11) (joinCost rfl high9Block12 (joinCost rfl high9Block13 high9Block14))) (joinCost rfl (joinCost rfl high9Block15 high9Block16) (joinCost rfl high9Block17 (joinCost rfl high9Block18 high9Block19)))))

theorem cost9 : headPrefix (tape 9)=427947426822 :=
  headPrefix_of_replay low9 middle9 high9

#print axioms cost9


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
