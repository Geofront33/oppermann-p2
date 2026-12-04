import OppermannP2.HalfGreavesRow38High4

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (213821255589, 41658760072) = (215918318119, 44665276435) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 2688 (0,0) = (215918318119, 44665276435) :=
  @joinHigh rowCost 6272 128 2560 (0,0) (213821255589, 41658760072) (215918318119, 44665276435) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (215918318119, 44665276435) = (217845319253, 47742911311) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 2816 (0,0) = (217845319253, 47742911311) :=
  @joinHigh rowCost 6144 128 2688 (0,0) (215918318119, 44665276435) (217845319253, 47742911311) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (217845319253, 47742911311) = (219674553657, 50891784525) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2944 (0,0) = (219674553657, 50891784525) :=
  @joinHigh rowCost 6016 128 2816 (0,0) (217845319253, 47742911311) (219674553657, 50891784525) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (219674553657, 50891784525) = (221396306555, 54112367922) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 3072 (0,0) = (221396306555, 54112367922) :=
  @joinHigh rowCost 5888 128 2944 (0,0) (219674553657, 50891784525) (221396306555, 54112367922) throughHigh6016 high5888

end OppermannP2.HalfGreaves.MixedPhysical.Row38
