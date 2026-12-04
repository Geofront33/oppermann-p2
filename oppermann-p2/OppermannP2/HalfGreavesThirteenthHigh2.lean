import OppermannP2.HalfGreavesThirteenthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (230933647139, 22269450438) = (236964369772, 26260386535) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1152 (0,0) = (236964369772, 26260386535) :=
  @joinHigh rowCost 4608 128 1024 (0,0) (230933647139, 22269450438) (236964369772, 26260386535) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (236964369772, 26260386535) = (242839924262, 30428120235) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1280 (0,0) = (242839924262, 30428120235) :=
  @joinHigh rowCost 4480 128 1152 (0,0) (236964369772, 26260386535) (242839924262, 30428120235) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (242839924262, 30428120235) = (250708836740, 34792030527) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1408 (0,0) = (250708836740, 34792030527) :=
  @joinHigh rowCost 4352 128 1280 (0,0) (242839924262, 30428120235) (250708836740, 34792030527) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (250708836740, 34792030527) = (257635111451, 39369286752) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1536 (0,0) = (257635111451, 39369286752) :=
  @joinHigh rowCost 4224 128 1408 (0,0) (250708836740, 34792030527) (257635111451, 39369286752) throughHigh4352 high4224

end OppermannP2.HalfGreaves.Reduced.Thirteenth
