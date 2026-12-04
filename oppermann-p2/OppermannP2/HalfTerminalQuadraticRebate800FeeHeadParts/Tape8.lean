import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low8 : lowWordFromBank (tape 8)=231060559315 :=
  headCostCheck% 231060559315

private theorem middle8Block0 : costWindow (middleCharge (tape 8)) 0 96=36239279073 :=
  headCostCheck% 36239279073

private theorem middle8 : costWindow (middleCharge (tape 8)) 0 96=36239279073 :=
  middle8Block0

private theorem high8Block0 : costWindow (centeredCharge (tape 8)) 0 256=19632265833 :=
  headCostCheck% 19632265833

private theorem high8Block1 : costWindow (centeredCharge (tape 8)) 256 256=16888639944 :=
  headCostCheck% 16888639944

private theorem high8Block2 : costWindow (centeredCharge (tape 8)) 512 256=14680412878 :=
  headCostCheck% 14680412878

private theorem high8Block3 : costWindow (centeredCharge (tape 8)) 768 256=12877013441 :=
  headCostCheck% 12877013441

private theorem high8Block4 : costWindow (centeredCharge (tape 8)) 1024 256=11385621929 :=
  headCostCheck% 11385621929

private theorem high8Block5 : costWindow (centeredCharge (tape 8)) 1280 256=10138426466 :=
  headCostCheck% 10138426466

private theorem high8Block6 : costWindow (centeredCharge (tape 8)) 1536 256=9085182060 :=
  headCostCheck% 9085182060

private theorem high8Block7 : costWindow (centeredCharge (tape 8)) 1792 256=8188097555 :=
  headCostCheck% 8188097555

private theorem high8Block8 : costWindow (centeredCharge (tape 8)) 2048 256=7418370889 :=
  headCostCheck% 7418370889

private theorem high8Block9 : costWindow (centeredCharge (tape 8)) 2304 256=6753803915 :=
  headCostCheck% 6753803915

private theorem high8Block10 : costWindow (centeredCharge (tape 8)) 2560 256=6177112949 :=
  headCostCheck% 6177112949

private theorem high8Block11 : costWindow (centeredCharge (tape 8)) 2816 256=5674712861 :=
  headCostCheck% 5674712861

private theorem high8Block12 : costWindow (centeredCharge (tape 8)) 3072 256=5236259052 :=
  headCostCheck% 5236259052

private theorem high8Block13 : costWindow (centeredCharge (tape 8)) 3328 256=4852169139 :=
  headCostCheck% 4852169139

private theorem high8Block14 : costWindow (centeredCharge (tape 8)) 3584 256=4514668446 :=
  headCostCheck% 4514668446

private theorem high8Block15 : costWindow (centeredCharge (tape 8)) 3840 256=4218052456 :=
  headCostCheck% 4218052456

private theorem high8Block16 : costWindow (centeredCharge (tape 8)) 4096 256=3957130549 :=
  headCostCheck% 3957130549

private theorem high8Block17 : costWindow (centeredCharge (tape 8)) 4352 256=3727551550 :=
  headCostCheck% 3727551550

private theorem high8Block18 : costWindow (centeredCharge (tape 8)) 4608 256=3525634676 :=
  headCostCheck% 3525634676

private theorem high8Block19 : costWindow (centeredCharge (tape 8)) 4864 128=1694825307 :=
  headCostCheck% 1694825307

private theorem high8 : costWindow (centeredCharge (tape 8)) 0 4992=160625951895 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high8Block0 high8Block1) (joinCost rfl high8Block2 (joinCost rfl high8Block3 high8Block4))) (joinCost rfl (joinCost rfl high8Block5 high8Block6) (joinCost rfl high8Block7 (joinCost rfl high8Block8 high8Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high8Block10 high8Block11) (joinCost rfl high8Block12 (joinCost rfl high8Block13 high8Block14))) (joinCost rfl (joinCost rfl high8Block15 high8Block16) (joinCost rfl high8Block17 (joinCost rfl high8Block18 high8Block19)))))

theorem cost8 : headPrefix (tape 8)=427925790283 :=
  headPrefix_of_replay low8 middle8 high8

#print axioms cost8


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
