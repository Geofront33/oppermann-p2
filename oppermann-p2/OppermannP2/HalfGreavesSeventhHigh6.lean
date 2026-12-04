import OppermannP2.HalfGreavesSeventhHigh5

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (333909183657, 136311474032) = (336391234237, 145495170746) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3200 (0,0) = (336391234237, 145495170746) :=
  @joinHigh rowCost 1792 128 3072 (0,0) (333909183657, 136311474032) (336391234237, 145495170746) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (336391234237, 145495170746) = (338759858465, 155005889949) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 3328 (0,0) = (338759858465, 155005889949) :=
  @joinHigh rowCost 1664 128 3200 (0,0) (336391234237, 145495170746) (338759858465, 155005889949) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (338759858465, 155005889949) = (341023332543, 164859702104) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3456 (0,0) = (341023332543, 164859702104) :=
  @joinHigh rowCost 1536 128 3328 (0,0) (338759858465, 155005889949) (341023332543, 164859702104) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (341023332543, 164859702104) = (343185041413, 175073593122) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3584 (0,0) = (343185041413, 175073593122) :=
  @joinHigh rowCost 1408 128 3456 (0,0) (341023332543, 164859702104) (343185041413, 175073593122) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Seventh
