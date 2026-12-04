import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low7 : lowWordFromBank (tape 7)=231035340702 :=
  headCostCheck% 231035340702

private theorem middle7Block0 : costWindow (middleCharge (tape 7)) 0 96=36234625425 :=
  headCostCheck% 36234625425

private theorem middle7 : costWindow (middleCharge (tape 7)) 0 96=36234625425 :=
  middle7Block0

private theorem high7Block0 : costWindow (centeredCharge (tape 7)) 0 256=19629635489 :=
  headCostCheck% 19629635489

private theorem high7Block1 : costWindow (centeredCharge (tape 7)) 256 256=16886311102 :=
  headCostCheck% 16886311102

private theorem high7Block2 : costWindow (centeredCharge (tape 7)) 512 256=14678335094 :=
  headCostCheck% 14678335094

private theorem high7Block3 : costWindow (centeredCharge (tape 7)) 768 256=12875147850 :=
  headCostCheck% 12875147850

private theorem high7Block4 : costWindow (centeredCharge (tape 7)) 1024 256=11383939117 :=
  headCostCheck% 11383939117

private theorem high7Block5 : costWindow (centeredCharge (tape 7)) 1280 256=10136905851 :=
  headCostCheck% 10136905851

private theorem high7Block6 : costWindow (centeredCharge (tape 7)) 1536 256=9083811639 :=
  headCostCheck% 9083811639

private theorem high7Block7 : costWindow (centeredCharge (tape 7)) 1792 256=8186874226 :=
  headCostCheck% 8186874226

private theorem high7Block8 : costWindow (centeredCharge (tape 7)) 2048 256=7417300701 :=
  headCostCheck% 7417300701

private theorem high7Block9 : costWindow (centeredCharge (tape 7)) 2304 256=6752902126 :=
  headCostCheck% 6752902126

private theorem high7Block10 : costWindow (centeredCharge (tape 7)) 2560 256=6176404000 :=
  headCostCheck% 6176404000

private theorem high7Block11 : costWindow (centeredCharge (tape 7)) 2816 256=5674226526 :=
  headCostCheck% 5674226526

private theorem high7Block12 : costWindow (centeredCharge (tape 7)) 3072 256=5236027880 :=
  headCostCheck% 5236027880

private theorem high7Block13 : costWindow (centeredCharge (tape 7)) 3328 256=4852231390 :=
  headCostCheck% 4852231390

private theorem high7Block14 : costWindow (centeredCharge (tape 7)) 3584 256=4514896157 :=
  headCostCheck% 4514896157

private theorem high7Block15 : costWindow (centeredCharge (tape 7)) 3840 256=4218438749 :=
  headCostCheck% 4218438749

private theorem high7Block16 : costWindow (centeredCharge (tape 7)) 4096 256=3957684843 :=
  headCostCheck% 3957684843

private theorem high7Block17 : costWindow (centeredCharge (tape 7)) 4352 256=3728282862 :=
  headCostCheck% 3728282862

private theorem high7Block18 : costWindow (centeredCharge (tape 7)) 4608 256=3526551126 :=
  headCostCheck% 3526551126

private theorem high7Block19 : costWindow (centeredCharge (tape 7)) 4864 128=1695351627 :=
  headCostCheck% 1695351627

private theorem high7 : costWindow (centeredCharge (tape 7)) 0 4992=160611258355 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high7Block0 high7Block1) (joinCost rfl high7Block2 (joinCost rfl high7Block3 high7Block4))) (joinCost rfl (joinCost rfl high7Block5 high7Block6) (joinCost rfl high7Block7 (joinCost rfl high7Block8 high7Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high7Block10 high7Block11) (joinCost rfl high7Block12 (joinCost rfl high7Block13 high7Block14))) (joinCost rfl (joinCost rfl high7Block15 high7Block16) (joinCost rfl high7Block17 (joinCost rfl high7Block18 high7Block19)))))

theorem cost7 : headPrefix (tape 7)=427881224482 :=
  headPrefix_of_replay low7 middle7 high7

#print axioms cost7


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
