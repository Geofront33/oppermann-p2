import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low5 : lowWordFromBank (tape 5)=231003927658 :=
  headCostCheck% 231003927658

private theorem middle5Block0 : costWindow (middleCharge (tape 5)) 0 96=36228828706 :=
  headCostCheck% 36228828706

private theorem middle5 : costWindow (middleCharge (tape 5)) 0 96=36228828706 :=
  middle5Block0

private theorem high5Block0 : costWindow (centeredCharge (tape 5)) 0 256=19626359071 :=
  headCostCheck% 19626359071

private theorem high5Block1 : costWindow (centeredCharge (tape 5)) 256 256=16883410231 :=
  headCostCheck% 16883410231

private theorem high5Block2 : costWindow (centeredCharge (tape 5)) 512 256=14675747013 :=
  headCostCheck% 14675747013

private theorem high5Block3 : costWindow (centeredCharge (tape 5)) 768 256=12872824200 :=
  headCostCheck% 12872824200

private theorem high5Block4 : costWindow (centeredCharge (tape 5)) 1024 256=11381843538 :=
  headCostCheck% 11381843538

private theorem high5Block5 : costWindow (centeredCharge (tape 5)) 1280 256=10135013180 :=
  headCostCheck% 10135013180

private theorem high5Block6 : costWindow (centeredCharge (tape 5)) 1536 256=9082107867 :=
  headCostCheck% 9082107867

private theorem high5Block7 : costWindow (centeredCharge (tape 5)) 1792 256=8185356794 :=
  headCostCheck% 8185356794

private theorem high5Block8 : costWindow (centeredCharge (tape 5)) 2048 256=7415979099 :=
  headCostCheck% 7415979099

private theorem high5Block9 : costWindow (centeredCharge (tape 5)) 2304 256=6751797959 :=
  headCostCheck% 6751797959

private theorem high5Block10 : costWindow (centeredCharge (tape 5)) 2560 256=6175550896 :=
  headCostCheck% 6175550896

private theorem high5Block11 : costWindow (centeredCharge (tape 5)) 2816 256=5673664576 :=
  headCostCheck% 5673664576

private theorem high5Block12 : costWindow (centeredCharge (tape 5)) 3072 256=5235783711 :=
  headCostCheck% 5235783711

private theorem high5Block13 : costWindow (centeredCharge (tape 5)) 3328 256=4852354638 :=
  headCostCheck% 4852354638

private theorem high5Block14 : costWindow (centeredCharge (tape 5)) 3584 256=4515603576 :=
  headCostCheck% 4515603576

private theorem high5Block15 : costWindow (centeredCharge (tape 5)) 3840 256=4219775840 :=
  headCostCheck% 4219775840

private theorem high5Block16 : costWindow (centeredCharge (tape 5)) 4096 256=3959684056 :=
  headCostCheck% 3959684056

private theorem high5Block17 : costWindow (centeredCharge (tape 5)) 4352 256=3730974715 :=
  headCostCheck% 3730974715

private theorem high5Block18 : costWindow (centeredCharge (tape 5)) 4608 256=3529959847 :=
  headCostCheck% 3529959847

private theorem high5Block19 : costWindow (centeredCharge (tape 5)) 4864 128=1697319098 :=
  headCostCheck% 1697319098

private theorem high5 : costWindow (centeredCharge (tape 5)) 0 4992=160601109905 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high5Block0 high5Block1) (joinCost rfl high5Block2 (joinCost rfl high5Block3 high5Block4))) (joinCost rfl (joinCost rfl high5Block5 high5Block6) (joinCost rfl high5Block7 (joinCost rfl high5Block8 high5Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high5Block10 high5Block11) (joinCost rfl high5Block12 (joinCost rfl high5Block13 high5Block14))) (joinCost rfl (joinCost rfl high5Block15 high5Block16) (joinCost rfl high5Block17 (joinCost rfl high5Block18 high5Block19)))))

theorem cost5 : headPrefix (tape 5)=427833866269 :=
  headPrefix_of_replay low5 middle5 high5

#print axioms cost5


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
