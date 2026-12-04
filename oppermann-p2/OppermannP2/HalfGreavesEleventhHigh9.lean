import OppermannP2.HalfGreavesEleventhHigh8

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (339180964435, 230874226881) = (341687766960, 242824579471) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4736 (0,0) = (341687766960, 242824579471) :=
  @joinHigh rowCost 768 128 4608 (0,0) (339180964435, 230874226881) (341687766960, 242824579471) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (341687766960, 242824579471) = (343356250177, 255278753549) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4864 (0,0) = (343356250177, 255278753549) :=
  @joinHigh rowCost 640 128 4736 (0,0) (341687766960, 242824579471) (343356250177, 255278753549) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (343356250177, 255278753549) = (345842470573, 268283086902) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4992 (0,0) = (345842470573, 268283086902) :=
  @joinHigh rowCost 512 128 4864 (0,0) (343356250177, 255278753549) (345842470573, 268283086902) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (345842470573, 268283086902) = (347427642696, 281878650906) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 5120 (0,0) = (347427642696, 281878650906) :=
  @joinHigh rowCost 384 128 4992 (0,0) (345842470573, 268283086902) (347427642696, 281878650906) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Eleventh
