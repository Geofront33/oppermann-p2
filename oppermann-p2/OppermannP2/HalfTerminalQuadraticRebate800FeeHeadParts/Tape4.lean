import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low4 : lowWordFromBank (tape 4)=230971905329 :=
  headCostCheck% 230971905329

private theorem middle4Block0 : costWindow (middleCharge (tape 4)) 0 96=36222919558 :=
  headCostCheck% 36222919558

private theorem middle4 : costWindow (middleCharge (tape 4)) 0 96=36222919558 :=
  middle4Block0

private theorem high4Block0 : costWindow (centeredCharge (tape 4)) 0 256=19623019095 :=
  headCostCheck% 19623019095

private theorem high4Block1 : costWindow (centeredCharge (tape 4)) 256 256=16880453076 :=
  headCostCheck% 16880453076

private theorem high4Block2 : costWindow (centeredCharge (tape 4)) 512 256=14673108720 :=
  headCostCheck% 14673108720

private theorem high4Block3 : costWindow (centeredCharge (tape 4)) 768 256=12870455477 :=
  headCostCheck% 12870455477

private theorem high4Block4 : costWindow (centeredCharge (tape 4)) 1024 256=11379707275 :=
  headCostCheck% 11379707275

private theorem high4Block5 : costWindow (centeredCharge (tape 4)) 1280 256=10133083590 :=
  headCostCheck% 10133083590

private theorem high4Block6 : costWindow (centeredCharge (tape 4)) 1536 256=9080370399 :=
  headCostCheck% 9080370399

private theorem high4Block7 : costWindow (centeredCharge (tape 4)) 1792 256=8183808299 :=
  headCostCheck% 8183808299

private theorem high4Block8 : costWindow (centeredCharge (tape 4)) 2048 256=7414628414 :=
  headCostCheck% 7414628414

private theorem high4Block9 : costWindow (centeredCharge (tape 4)) 2304 256=6750665698 :=
  headCostCheck% 6750665698

private theorem high4Block10 : costWindow (centeredCharge (tape 4)) 2560 256=6174669594 :=
  headCostCheck% 6174669594

private theorem high4Block11 : costWindow (centeredCharge (tape 4)) 2816 256=5673072398 :=
  headCostCheck% 5673072398

private theorem high4Block12 : costWindow (centeredCharge (tape 4)) 3072 256=5235512534 :=
  headCostCheck% 5235512534

private theorem high4Block13 : costWindow (centeredCharge (tape 4)) 3328 256=4852518217 :=
  headCostCheck% 4852518217

private theorem high4Block14 : costWindow (centeredCharge (tape 4)) 3584 256=4516374291 :=
  headCostCheck% 4516374291

private theorem high4Block15 : costWindow (centeredCharge (tape 4)) 3840 256=4221188819 :=
  headCostCheck% 4221188819

private theorem high4Block16 : costWindow (centeredCharge (tape 4)) 4096 256=3961772059 :=
  headCostCheck% 3961772059

private theorem high4Block17 : costWindow (centeredCharge (tape 4)) 4352 256=3733768634 :=
  headCostCheck% 3733768634

private theorem high4Block18 : costWindow (centeredCharge (tape 4)) 4608 256=3533480399 :=
  headCostCheck% 3533480399

private theorem high4Block19 : costWindow (centeredCharge (tape 4)) 4864 128=1699348894 :=
  headCostCheck% 1699348894

private theorem high4 : costWindow (centeredCharge (tape 4)) 0 4992=160591005882 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high4Block0 high4Block1) (joinCost rfl high4Block2 (joinCost rfl high4Block3 high4Block4))) (joinCost rfl (joinCost rfl high4Block5 high4Block6) (joinCost rfl high4Block7 (joinCost rfl high4Block8 high4Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high4Block10 high4Block11) (joinCost rfl high4Block12 (joinCost rfl high4Block13 high4Block14))) (joinCost rfl (joinCost rfl high4Block15 high4Block16) (joinCost rfl high4Block17 (joinCost rfl high4Block18 high4Block19)))))

theorem cost4 : headPrefix (tape 4)=427785830769 :=
  headPrefix_of_replay low4 middle4 high4

#print axioms cost4


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
