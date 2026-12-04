import OppermannP2.HalfGreavesMixedRow42High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (212171460449, 49310898637) = (213748596755, 52290389833) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(212171460449, 49310898637)) (result:=(213748596755, 52290389833)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 3200 (0,0) = (213748596755, 52290389833) :=
  @joinHigh rowCost 6272 128 3072 (0,0) (212171460449, 49310898637) (213748596755, 52290389833) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (213748596755, 52290389833) = (215253660066, 55333946776) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(213748596755, 52290389833)) (result:=(215253660066, 55333946776)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3328 (0,0) = (215253660066, 55333946776) :=
  @joinHigh rowCost 6144 128 3200 (0,0) (213748596755, 52290389833) (215253660066, 55333946776) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (215253660066, 55333946776) = (216691909220, 58442503479) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(215253660066, 55333946776)) (result:=(216691909220, 58442503479)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3456 (0,0) = (216691909220, 58442503479) :=
  @joinHigh rowCost 6016 128 3328 (0,0) (215253660066, 55333946776) (216691909220, 58442503479) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (216691909220, 58442503479) = (218065495065, 61616871423) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(216691909220, 58442503479)) (result:=(218065495065, 61616871423)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 3584 (0,0) = (218065495065, 61616871423) :=
  @joinHigh rowCost 5888 128 3456 (0,0) (216691909220, 58442503479) (218065495065, 61616871423) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (218065495065, 61616871423) = (219375739374, 64858142045) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(218065495065, 61616871423)) (result:=(219375739374, 64858142045)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 3712 (0,0) = (219375739374, 64858142045) :=
  @joinHigh rowCost 5760 128 3584 (0,0) (218065495065, 61616871423) (219375739374, 64858142045) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (219375739374, 64858142045) = (220628532527, 68167384369) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(219375739374, 64858142045)) (result:=(220628532527, 68167384369)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 3840 (0,0) = (220628532527, 68167384369) :=
  @joinHigh rowCost 5632 128 3712 (0,0) (219375739374, 64858142045) (220628532527, 68167384369) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (220628532527, 68167384369) = (221877527099, 71546048410) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(220628532527, 68167384369)) (result:=(221877527099, 71546048410)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 3968 (0,0) = (221877527099, 71546048410) :=
  @joinHigh rowCost 5504 128 3840 (0,0) (220628532527, 68167384369) (221877527099, 71546048410) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (221877527099, 71546048410) = (223218492527, 74997193948) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(221877527099, 71546048410)) (result:=(223218492527, 74997193948)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 4096 (0,0) = (223218492527, 74997193948) :=
  @joinHigh rowCost 5376 128 3968 (0,0) (221877527099, 71546048410) (223218492527, 74997193948) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (223218492527, 74997193948) = (224535755828, 78523611042) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(223218492527, 74997193948)) (result:=(224535755828, 78523611042)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 4224 (0,0) = (224535755828, 78523611042) :=
  @joinHigh rowCost 5248 128 4096 (0,0) (223218492527, 74997193948) (224535755828, 78523611042) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (224535755828, 78523611042) = (225874010659, 82127966463) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(224535755828, 78523611042)) (result:=(225874010659, 82127966463)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4352 (0,0) = (225874010659, 82127966463) :=
  @joinHigh rowCost 5120 128 4224 (0,0) (224535755828, 78523611042) (225874010659, 82127966463) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (225874010659, 82127966463) = (227222315355, 85812705051) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(225874010659, 82127966463)) (result:=(227222315355, 85812705051)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4480 (0,0) = (227222315355, 85812705051) :=
  @joinHigh rowCost 4992 128 4352 (0,0) (225874010659, 82127966463) (227222315355, 85812705051) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (227222315355, 85812705051) = (228537531592, 89580230189) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(227222315355, 85812705051)) (result:=(228537531592, 89580230189)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 4608 (0,0) = (228537531592, 89580230189) :=
  @joinHigh rowCost 4864 128 4480 (0,0) (227222315355, 85812705051) (228537531592, 89580230189) throughHigh4992 high4864

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
