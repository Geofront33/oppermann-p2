import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low10 : lowWordFromBank (tape 10)=231083366527 :=
  headCostCheck% 231083366527

private theorem middle10Block0 : costWindow (middleCharge (tape 10)) 0 96=36243487744 :=
  headCostCheck% 36243487744

private theorem middle10 : costWindow (middleCharge (tape 10)) 0 96=36243487744 :=
  middle10Block0

private theorem high10Block0 : costWindow (centeredCharge (tape 10)) 0 256=19634644673 :=
  headCostCheck% 19634644673

private theorem high10Block1 : costWindow (centeredCharge (tape 10)) 256 256=16890746125 :=
  headCostCheck% 16890746125

private theorem high10Block2 : costWindow (centeredCharge (tape 10)) 512 256=14682291988 :=
  headCostCheck% 14682291988

private theorem high10Block3 : costWindow (centeredCharge (tape 10)) 768 256=12878700695 :=
  headCostCheck% 12878700695

private theorem high10Block4 : costWindow (centeredCharge (tape 10)) 1024 256=11387143958 :=
  headCostCheck% 11387143958

private theorem high10Block5 : costWindow (centeredCharge (tape 10)) 1280 256=10139802058 :=
  headCostCheck% 10139802058

private theorem high10Block6 : costWindow (centeredCharge (tape 10)) 1536 256=9086422133 :=
  headCostCheck% 9086422133

private theorem high10Block7 : costWindow (centeredCharge (tape 10)) 1792 256=8189205224 :=
  headCostCheck% 8189205224

private theorem high10Block8 : costWindow (centeredCharge (tape 10)) 2048 256=7419340945 :=
  headCostCheck% 7419340945

private theorem high10Block9 : costWindow (centeredCharge (tape 10)) 2304 256=6754622917 :=
  headCostCheck% 6754622917

private theorem high10Block10 : costWindow (centeredCharge (tape 10)) 2560 256=6177759188 :=
  headCostCheck% 6177759188

private theorem high10Block11 : costWindow (centeredCharge (tape 10)) 2816 256=5675159564 :=
  headCostCheck% 5675159564

private theorem high10Block12 : costWindow (centeredCharge (tape 10)) 3072 256=5236483308 :=
  headCostCheck% 5236483308

private theorem high10Block13 : costWindow (centeredCharge (tape 10)) 3328 256=4852112644 :=
  headCostCheck% 4852112644

private theorem high10Block14 : costWindow (centeredCharge (tape 10)) 3584 256=4514167452 :=
  headCostCheck% 4514167452

private theorem high10Block15 : costWindow (centeredCharge (tape 10)) 3840 256=4217067077 :=
  headCostCheck% 4217067077

private theorem high10Block16 : costWindow (centeredCharge (tape 10)) 4096 256=3955635579 :=
  headCostCheck% 3955635579

private theorem high10Block17 : costWindow (centeredCharge (tape 10)) 4352 256=3725523330 :=
  headCostCheck% 3725523330

private theorem high10Block18 : costWindow (centeredCharge (tape 10)) 4608 256=3523051983 :=
  headCostCheck% 3523051983

private theorem high10Block19 : costWindow (centeredCharge (tape 10)) 4864 128=1693331306 :=
  headCostCheck% 1693331306

private theorem high10 : costWindow (centeredCharge (tape 10)) 0 4992=160633212147 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high10Block0 high10Block1) (joinCost rfl high10Block2 (joinCost rfl high10Block3 high10Block4))) (joinCost rfl (joinCost rfl high10Block5 high10Block6) (joinCost rfl high10Block7 (joinCost rfl high10Block8 high10Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high10Block10 high10Block11) (joinCost rfl high10Block12 (joinCost rfl high10Block13 high10Block14))) (joinCost rfl (joinCost rfl high10Block15 high10Block16) (joinCost rfl high10Block17 (joinCost rfl high10Block18 high10Block19)))))

theorem cost10 : headPrefix (tape 10)=427960066418 :=
  headPrefix_of_replay low10 middle10 high10

#print axioms cost10


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
