import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low1 : lowWordFromBank (tape 1)=230712474414 :=
  headCostCheck% 230712474414

private theorem middle1Block0 : costWindow (middleCharge (tape 1)) 0 96=36175046203 :=
  headCostCheck% 36175046203

private theorem middle1 : costWindow (middleCharge (tape 1)) 0 96=36175046203 :=
  middle1Block0

private theorem high1Block0 : costWindow (centeredCharge (tape 1)) 0 256=19595960056 :=
  headCostCheck% 19595960056

private theorem high1Block1 : costWindow (centeredCharge (tape 1)) 256 256=16856495881 :=
  headCostCheck% 16856495881

private theorem high1Block2 : costWindow (centeredCharge (tape 1)) 512 256=14651735739 :=
  headCostCheck% 14651735739

private theorem high1Block3 : costWindow (centeredCharge (tape 1)) 768 256=12851269408 :=
  headCostCheck% 12851269408

private theorem high1Block4 : costWindow (centeredCharge (tape 1)) 1024 256=11362412159 :=
  headCostCheck% 11362412159

private theorem high1Block5 : costWindow (centeredCharge (tape 1)) 1280 256=10117478988 :=
  headCostCheck% 10117478988

private theorem high1Block6 : costWindow (centeredCharge (tape 1)) 1536 256=9066350873 :=
  headCostCheck% 9066350873

private theorem high1Block7 : costWindow (centeredCharge (tape 1)) 1792 256=8171365542 :=
  headCostCheck% 8171365542

private theorem high1Block8 : costWindow (centeredCharge (tape 1)) 2048 256=7403856302 :=
  headCostCheck% 7403856302

private theorem high1Block9 : costWindow (centeredCharge (tape 1)) 2304 256=6741756694 :=
  headCostCheck% 6741756694

private theorem high1Block10 : costWindow (centeredCharge (tape 1)) 2560 256=6167914028 :=
  headCostCheck% 6167914028

private theorem high1Block11 : costWindow (centeredCharge (tape 1)) 2816 256=5668781896 :=
  headCostCheck% 5668781896

private theorem high1Block12 : costWindow (centeredCharge (tape 1)) 3072 256=5234057947 :=
  headCostCheck% 5234057947

private theorem high1Block13 : costWindow (centeredCharge (tape 1)) 3328 256=4855665418 :=
  headCostCheck% 4855665418

private theorem high1Block14 : costWindow (centeredCharge (tape 1)) 3584 256=4524621507 :=
  headCostCheck% 4524621507

private theorem high1Block15 : costWindow (centeredCharge (tape 1)) 3840 256=4234806738 :=
  headCostCheck% 4234806738

private theorem high1Block16 : costWindow (centeredCharge (tape 1)) 4096 256=3981024008 :=
  headCostCheck% 3981024008

private theorem high1Block17 : costWindow (centeredCharge (tape 1)) 4352 256=3758901915 :=
  headCostCheck% 3758901915

private theorem high1Block18 : costWindow (centeredCharge (tape 1)) 4608 256=3565019345 :=
  headCostCheck% 3565019345

private theorem high1Block19 : costWindow (centeredCharge (tape 1)) 4864 128=1727353776 :=
  headCostCheck% 1727353776

private theorem high1 : costWindow (centeredCharge (tape 1)) 0 4992=160536828220 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high1Block0 high1Block1) (joinCost rfl high1Block2 (joinCost rfl high1Block3 high1Block4))) (joinCost rfl (joinCost rfl high1Block5 high1Block6) (joinCost rfl high1Block7 (joinCost rfl high1Block8 high1Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high1Block10 high1Block11) (joinCost rfl high1Block12 (joinCost rfl high1Block13 high1Block14))) (joinCost rfl (joinCost rfl high1Block15 high1Block16) (joinCost rfl high1Block17 (joinCost rfl high1Block18 high1Block19)))))

theorem cost1 : headPrefix (tape 1)=427424348837 :=
  headPrefix_of_replay low1 middle1 high1

#print axioms cost1


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
