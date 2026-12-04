import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low12 : lowWordFromBank (tape 12)=231089869605 :=
  headCostCheck% 231089869605

private theorem middle12Block0 : costWindow (middleCharge (tape 12)) 0 96=36244687765 :=
  headCostCheck% 36244687765

private theorem middle12 : costWindow (middleCharge (tape 12)) 0 96=36244687765 :=
  middle12Block0

private theorem high12Block0 : costWindow (centeredCharge (tape 12)) 0 256=19635322955 :=
  headCostCheck% 19635322955

private theorem high12Block1 : costWindow (centeredCharge (tape 12)) 256 256=16891346665 :=
  headCostCheck% 16891346665

private theorem high12Block2 : costWindow (centeredCharge (tape 12)) 512 256=14682827780 :=
  headCostCheck% 14682827780

private theorem high12Block3 : costWindow (centeredCharge (tape 12)) 768 256=12879181792 :=
  headCostCheck% 12879181792

private theorem high12Block4 : costWindow (centeredCharge (tape 12)) 1024 256=11387577978 :=
  headCostCheck% 11387577978

private theorem high12Block5 : costWindow (centeredCharge (tape 12)) 1280 256=10140194348 :=
  headCostCheck% 10140194348

private theorem high12Block6 : costWindow (centeredCharge (tape 12)) 1536 256=9086775845 :=
  headCostCheck% 9086775845

private theorem high12Block7 : costWindow (centeredCharge (tape 12)) 1792 256=8189521291 :=
  headCostCheck% 8189521291

private theorem high12Block8 : costWindow (centeredCharge (tape 12)) 2048 256=7419617932 :=
  headCostCheck% 7419617932

private theorem high12Block9 : costWindow (centeredCharge (tape 12)) 2304 256=6754857024 :=
  headCostCheck% 6754857024

private theorem high12Block10 : costWindow (centeredCharge (tape 12)) 2560 256=6177944335 :=
  headCostCheck% 6177944335

private theorem high12Block11 : costWindow (centeredCharge (tape 12)) 2816 256=5675288124 :=
  headCostCheck% 5675288124

private theorem high12Block12 : costWindow (centeredCharge (tape 12)) 3072 256=5236548731 :=
  headCostCheck% 5236548731

private theorem high12Block13 : costWindow (centeredCharge (tape 12)) 3328 256=4852096934 :=
  headCostCheck% 4852096934

private theorem high12Block14 : costWindow (centeredCharge (tape 12)) 3584 256=4514004960 :=
  headCostCheck% 4514004960

private theorem high12Block15 : costWindow (centeredCharge (tape 12)) 3840 256=4216741057 :=
  headCostCheck% 4216741057

private theorem high12Block16 : costWindow (centeredCharge (tape 12)) 4096 256=3955137446 :=
  headCostCheck% 3955137446

private theorem high12Block17 : costWindow (centeredCharge (tape 12)) 4352 256=3724845075 :=
  headCostCheck% 3724845075

private theorem high12Block18 : costWindow (centeredCharge (tape 12)) 4608 256=3522186136 :=
  headCostCheck% 3522186136

private theorem high12Block19 : costWindow (centeredCharge (tape 12)) 4864 128=1692829748 :=
  headCostCheck% 1692829748

private theorem high12 : costWindow (centeredCharge (tape 12)) 0 4992=160634846156 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high12Block0 high12Block1) (joinCost rfl high12Block2 (joinCost rfl high12Block3 high12Block4))) (joinCost rfl (joinCost rfl high12Block5 high12Block6) (joinCost rfl high12Block7 (joinCost rfl high12Block8 high12Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high12Block10 high12Block11) (joinCost rfl high12Block12 (joinCost rfl high12Block13 high12Block14))) (joinCost rfl (joinCost rfl high12Block15 high12Block16) (joinCost rfl high12Block17 (joinCost rfl high12Block18 high12Block19)))))

theorem cost12 : headPrefix (tape 12)=427969403526 :=
  headPrefix_of_replay low12 middle12 high12

#print axioms cost12


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
