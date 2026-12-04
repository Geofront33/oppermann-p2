import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadData

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (costWindow joinCost middleCharge centeredCharge headPrefix headPrefix_of_replay)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 1500000

private theorem low11 : lowWordFromBank (tape 11)=231088476560 :=
  headCostCheck% 231088476560

private theorem middle11Block0 : costWindow (middleCharge (tape 11)) 0 96=36244430707 :=
  headCostCheck% 36244430707

private theorem middle11 : costWindow (middleCharge (tape 11)) 0 96=36244430707 :=
  middle11Block0

private theorem high11Block0 : costWindow (centeredCharge (tape 11)) 0 256=19635177661 :=
  headCostCheck% 19635177661

private theorem high11Block1 : costWindow (centeredCharge (tape 11)) 256 256=16891218029 :=
  headCostCheck% 16891218029

private theorem high11Block2 : costWindow (centeredCharge (tape 11)) 512 256=14682713020 :=
  headCostCheck% 14682713020

private theorem high11Block3 : costWindow (centeredCharge (tape 11)) 768 256=12879078741 :=
  headCostCheck% 12879078741

private theorem high11Block4 : costWindow (centeredCharge (tape 11)) 1024 256=11387485008 :=
  headCostCheck% 11387485008

private theorem high11Block5 : costWindow (centeredCharge (tape 11)) 1280 256=10140110311 :=
  headCostCheck% 10140110311

private theorem high11Block6 : costWindow (centeredCharge (tape 11)) 1536 256=9086700066 :=
  headCostCheck% 9086700066

private theorem high11Block7 : costWindow (centeredCharge (tape 11)) 1792 256=8189453577 :=
  headCostCheck% 8189453577

private theorem high11Block8 : costWindow (centeredCharge (tape 11)) 2048 256=7419558573 :=
  headCostCheck% 7419558573

private theorem high11Block9 : costWindow (centeredCharge (tape 11)) 2304 256=6754806855 :=
  headCostCheck% 6754806855

private theorem high11Block10 : costWindow (centeredCharge (tape 11)) 2560 256=6177904633 :=
  headCostCheck% 6177904633

private theorem high11Block11 : costWindow (centeredCharge (tape 11)) 2816 256=5675260522 :=
  headCostCheck% 5675260522

private theorem high11Block12 : costWindow (centeredCharge (tape 11)) 3072 256=5236534669 :=
  headCostCheck% 5236534669

private theorem high11Block13 : costWindow (centeredCharge (tape 11)) 3328 256=4852103849 :=
  headCostCheck% 4852103849

private theorem high11Block14 : costWindow (centeredCharge (tape 11)) 3584 256=4514066096 :=
  headCostCheck% 4514066096

private theorem high11Block15 : costWindow (centeredCharge (tape 11)) 3840 256=4216864124 :=
  headCostCheck% 4216864124

private theorem high11Block16 : costWindow (centeredCharge (tape 11)) 4096 256=3955325683 :=
  headCostCheck% 3955325683

private theorem high11Block17 : costWindow (centeredCharge (tape 11)) 4352 256=3725101536 :=
  headCostCheck% 3725101536

private theorem high11Block18 : costWindow (centeredCharge (tape 11)) 4608 256=3522513654 :=
  headCostCheck% 3522513654

private theorem high11Block19 : costWindow (centeredCharge (tape 11)) 4864 128=1693019517 :=
  headCostCheck% 1693019517

private theorem high11 : costWindow (centeredCharge (tape 11)) 0 4992=160634996124 :=
  (joinCost rfl (joinCost rfl (joinCost rfl (joinCost rfl high11Block0 high11Block1) (joinCost rfl high11Block2 (joinCost rfl high11Block3 high11Block4))) (joinCost rfl (joinCost rfl high11Block5 high11Block6) (joinCost rfl high11Block7 (joinCost rfl high11Block8 high11Block9)))) (joinCost rfl (joinCost rfl (joinCost rfl high11Block10 high11Block11) (joinCost rfl high11Block12 (joinCost rfl high11Block13 high11Block14))) (joinCost rfl (joinCost rfl high11Block15 high11Block16) (joinCost rfl high11Block17 (joinCost rfl high11Block18 high11Block19)))))

theorem cost11 : headPrefix (tape 11)=427967903391 :=
  headPrefix_of_replay low11 middle11 high11

#print axioms cost11


end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
