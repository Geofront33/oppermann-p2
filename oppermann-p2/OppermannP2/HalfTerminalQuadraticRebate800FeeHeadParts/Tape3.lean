import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low3 : lowWordFromBank (tape 3)=230920753199 :=
  headCostCheck% 230920753199

private theorem middle3Block0 : costWindow (middleCharge (tape 3)) 0 96=36213480347 :=
  headCostCheck% 36213480347

private theorem middle3 : costWindow (middleCharge (tape 3)) 0 96=36213480347 :=
  middle3Block0

private theorem high3Block0 : costWindow (centeredCharge (tape 3)) 0 256=19617683838 :=
  headCostCheck% 19617683838

private theorem high3Block1 : costWindow (centeredCharge (tape 3)) 256 256=16875729386 :=
  headCostCheck% 16875729386

private theorem high3Block2 : costWindow (centeredCharge (tape 3)) 512 256=14668894417 :=
  headCostCheck% 14668894417

private theorem high3Block3 : costWindow (centeredCharge (tape 3)) 768 256=12866671928 :=
  headCostCheck% 12866671928

private theorem high3Block4 : costWindow (centeredCharge (tape 3)) 1024 256=11376295448 :=
  headCostCheck% 11376295448

private theorem high3Block5 : costWindow (centeredCharge (tape 3)) 1280 256=10130002763 :=
  headCostCheck% 10130002763

private theorem high3Block6 : costWindow (centeredCharge (tape 3)) 1536 256=9077598015 :=
  headCostCheck% 9077598015

private theorem high3Block7 : costWindow (centeredCharge (tape 3)) 1792 256=8181340213 :=
  headCostCheck% 8181340213

private theorem high3Block8 : costWindow (centeredCharge (tape 3)) 2048 256=7412479978 :=
  headCostCheck% 7412479978

private theorem high3Block9 : costWindow (centeredCharge (tape 3)) 2304 256=6748871254 :=
  headCostCheck% 6748871254

private theorem high3Block10 : costWindow (centeredCharge (tape 3)) 2560 256=6173282676 :=
  headCostCheck% 6173282676

private theorem high3Block11 : costWindow (centeredCharge (tape 3)) 2816 256=5672154218 :=
  headCostCheck% 5672154218

private theorem high3Block12 : costWindow (centeredCharge (tape 3)) 3072 256=5235113844 :=
  headCostCheck% 5235113844

private theorem high3Block13 : costWindow (centeredCharge (tape 3)) 3328 256=4852881764 :=
  headCostCheck% 4852881764

private theorem high3Block14 : costWindow (centeredCharge (tape 3)) 3584 256=4517737621 :=
  headCostCheck% 4517737621

private theorem high3Block15 : costWindow (centeredCharge (tape 3)) 3840 256=4223601628 :=
  headCostCheck% 4223601628

private theorem high3Block16 : costWindow (centeredCharge (tape 3)) 4096 256=3965287174 :=
  headCostCheck% 3965287174

private theorem high3Block17 : costWindow (centeredCharge (tape 3)) 4352 256=3738436179 :=
  headCostCheck% 3738436179

private theorem high3Block18 : costWindow (centeredCharge (tape 3)) 4608 256=3539325128 :=
  headCostCheck% 3539325128

private theorem high3Block19 : costWindow (centeredCharge (tape 3)) 4864 128=1702714922 :=
  headCostCheck% 1702714922

private theorem high3 : costWindow (centeredCharge (tape 3)) 0 4992=160576102394 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high3Block0 high3Block1) (joinCost rfl high3Block2 (joinCost rfl high3Block3 high3Block4))) (joinCost rfl (joinCost rfl high3Block5 high3Block6) (joinCost rfl high3Block7 (joinCost rfl high3Block8 high3Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high3Block10 high3Block11) (joinCost rfl high3Block12 (joinCost rfl high3Block13 high3Block14))) (joinCost rfl (joinCost rfl high3Block15 high3Block16) (joinCost rfl high3Block17 (joinCost rfl high3Block18 high3Block19)))))

theorem cost3 : headPrefix (tape 3)=427710335940 :=
  headPrefix_of_replay low3 middle3 high3

#print axioms cost3


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
