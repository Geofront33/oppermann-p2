import OppermannP2.HalfGreavesInitial46High2

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (375251140591, 88427122934) = (384106175126, 99761603874) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1664 (0,0) = (384106175126, 99761603874) :=
  @joinHigh rowCost 1408 128 1536 (0,0) (375251140591, 88427122934) (384106175126, 99761603874) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (384106175126, 99761603874) = (392654934933, 111718072917) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1792 (0,0) = (392654934933, 111718072917) :=
  @joinHigh rowCost 1280 128 1664 (0,0) (384106175126, 99761603874) (392654934933, 111718072917) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (392654934933, 111718072917) = (399878163218, 124298847910) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1920 (0,0) = (399878163218, 124298847910) :=
  @joinHigh rowCost 1152 128 1792 (0,0) (392654934933, 111718072917) (399878163218, 124298847910) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (399878163218, 124298847910) = (406585526602, 137526069078) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2048 (0,0) = (406585526602, 137526069078) :=
  @joinHigh rowCost 1024 128 1920 (0,0) (399878163218, 124298847910) (406585526602, 137526069078) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Initial46
