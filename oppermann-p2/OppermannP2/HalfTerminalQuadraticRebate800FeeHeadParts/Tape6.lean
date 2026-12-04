import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low6 : lowWordFromBank (tape 6)=231022698176 :=
  headCostCheck% 231022698176

private theorem middle6Block0 : costWindow (middleCharge (tape 6)) 0 96=36232292483 :=
  headCostCheck% 36232292483

private theorem middle6 : costWindow (middleCharge (tape 6)) 0 96=36232292483 :=
  middle6Block0

private theorem high6Block0 : costWindow (centeredCharge (tape 6)) 0 256=19628316859 :=
  headCostCheck% 19628316859

private theorem high6Block1 : costWindow (centeredCharge (tape 6)) 256 256=16885143621 :=
  headCostCheck% 16885143621

private theorem high6Block2 : costWindow (centeredCharge (tape 6)) 512 256=14677293511 :=
  headCostCheck% 14677293511

private theorem high6Block3 : costWindow (centeredCharge (tape 6)) 768 256=12874212707 :=
  headCostCheck% 12874212707

private theorem high6Block4 : costWindow (centeredCharge (tape 6)) 1024 256=11383095880 :=
  headCostCheck% 11383095880

private theorem high6Block5 : costWindow (centeredCharge (tape 6)) 1280 256=10136144557 :=
  headCostCheck% 10136144557

private theorem high6Block6 : costWindow (centeredCharge (tape 6)) 1536 256=9083126976 :=
  headCostCheck% 9083126976

private theorem high6Block7 : costWindow (centeredCharge (tape 6)) 1792 256=8186265660 :=
  headCostCheck% 8186265660

private theorem high6Block8 : costWindow (centeredCharge (tape 6)) 2048 256=7416772833 :=
  headCostCheck% 7416772833

private theorem high6Block9 : costWindow (centeredCharge (tape 6)) 2304 256=6752464761 :=
  headCostCheck% 6752464761

private theorem high6Block10 : costWindow (centeredCharge (tape 6)) 2560 256=6176072071 :=
  headCostCheck% 6176072071

private theorem high6Block11 : costWindow (centeredCharge (tape 6)) 2816 256=5674017818 :=
  headCostCheck% 5674017818

private theorem high6Block12 : costWindow (centeredCharge (tape 6)) 3072 256=5235950274 :=
  headCostCheck% 5235950274

private theorem high6Block13 : costWindow (centeredCharge (tape 6)) 3328 256=4852273804 :=
  headCostCheck% 4852273804

private theorem high6Block14 : costWindow (centeredCharge (tape 6)) 3584 256=4515150913 :=
  headCostCheck% 4515150913

private theorem high6Block15 : costWindow (centeredCharge (tape 6)) 3840 256=4218925264 :=
  headCostCheck% 4218925264

private theorem high6Block16 : costWindow (centeredCharge (tape 6)) 4096 256=3958415094 :=
  headCostCheck% 3958415094

private theorem high6Block17 : costWindow (centeredCharge (tape 6)) 4352 256=3729268135 :=
  headCostCheck% 3729268135

private theorem high6Block18 : costWindow (centeredCharge (tape 6)) 4608 256=3527800719 :=
  headCostCheck% 3527800719

private theorem high6Block19 : costWindow (centeredCharge (tape 6)) 4864 128=1696073180 :=
  headCostCheck% 1696073180

private theorem high6 : costWindow (centeredCharge (tape 6)) 0 4992=160606784637 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high6Block0 high6Block1) (joinCost rfl high6Block2 (joinCost rfl high6Block3 high6Block4))) (joinCost rfl (joinCost rfl high6Block5 high6Block6) (joinCost rfl high6Block7 (joinCost rfl high6Block8 high6Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high6Block10 high6Block11) (joinCost rfl high6Block12 (joinCost rfl high6Block13 high6Block14))) (joinCost rfl (joinCost rfl high6Block15 high6Block16) (joinCost rfl high6Block17 (joinCost rfl high6Block18 high6Block19)))))

theorem cost6 : headPrefix (tape 6)=427861775296 :=
  headPrefix_of_replay low6 middle6 high6

#print axioms cost6


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
